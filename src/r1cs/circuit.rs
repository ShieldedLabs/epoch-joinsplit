//! Frame definitions, invocation layout and constraint checks for IWK1.
//!
//! The loader reads the kernel once. A chip definition describes one frame,
//! while the layout and copy ports say where its instances live.

mod blake3_frame;
mod kernel;
mod matrices;
mod nodes;

use super::stored_matrix::{StoredBody, StoredCsr};
use rayon::prelude::*;

pub(super) use blake3_frame::MIX_PAIRS;
pub use blake3_frame::eval_blake3_abc_inv;
pub use kernel::KernelCircuit;
pub(super) use kernel::Reader;
pub use matrices::{
    Csr, DensePinBlock, StructuredBody, StructuredSide, eval_chip_csr_packets,
    eval_structured_side_packets,
};
pub use nodes::Invocations;

pub type Form = Vec<u32>;
pub use super::bus::Bus;

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum ArgSpan {
    Zero {
        len: u32,
    },
    One {
        len: u32,
    },
    Pins {
        start_pin: u32,
        len: u32,
    },
    Priv {
        slot: u32,
        start_bit: u32,
        len: u32,
    },
    ChildOut {
        call_idx: u32,
        start_bit: u32,
        len: u32,
    },
    Form(Form),
}

#[derive(Clone, Debug)]
pub struct CallSite {
    pub callee_idx: u32,
    pub ret_pin: u32,
    pub ret_bits: u32,
    pub arg_spans: Vec<ArgSpan>,
    pub expected: Bus,
    /// The runs of adjacent constant and form arguments, each as one bus.
    pub(crate) arg_runs: Vec<ArgRun>,
}

/// Consecutive arguments of one call that are constants or XOR forms of the caller's pins,
/// gathered into one bus so that the callee's inputs are written a word at a time.
#[derive(Clone, Debug)]
pub(crate) struct ArgRun {
    /// The index of the first of them in `arg_spans`, and how many there are.
    pub first: u32,
    pub spans: u32,
    pub bus: Bus,
}

impl ArgRun {
    /// A constant span longer than this stays on its own: it is one fill, or nothing.
    const CONSTANT_BITS: u32 = 64;

    /// The runs among `spans`. A run has at least two spans, and something other than zeros.
    fn plan(spans: &[ArgSpan]) -> Vec<Self> {
        let joins = |span: &ArgSpan| match span {
            ArgSpan::Form(_) => true,
            ArgSpan::Zero { len } | ArgSpan::One { len } => *len <= Self::CONSTANT_BITS,
            _ => false,
        };
        let mut runs = Vec::new();
        let mut at = 0;
        while at < spans.len() {
            let count = spans[at..].iter().take_while(|span| joins(span)).count();
            let run = &spans[at..at + count];
            if count >= 2 && run.iter().any(|span| !matches!(span, ArgSpan::Zero { .. })) {
                let (mut ends, mut pins) = (Vec::new(), Vec::new());
                for span in run {
                    let (bits, form) = match span {
                        ArgSpan::Form(form) => (1, &form[..]),
                        ArgSpan::Zero { len } => (*len, &[][..]),
                        ArgSpan::One { len } => (*len, &[0][..]),
                        _ => unreachable!("only constants and forms join a run"),
                    };
                    for _ in 0..bits {
                        pins.extend_from_slice(form);
                        let end =
                            u32::try_from(pins.len()).expect("bus exceeds 32-bit pin offsets");
                        ends.push(end);
                    }
                }
                runs.push(Self {
                    first: at as u32,
                    spans: count as u32,
                    bus: Bus::from_parts(ends, pins),
                });
            }
            at += count.max(1);
        }
        runs
    }
}

/// Transposed masks for dense affine lookups with at most 192 output bits.
/// Each set input bit contributes three words to the output by XOR.
#[derive(Clone, Debug)]
pub struct FastAffineTable {
    pub out_pin: u32,
    pub out_bits: usize,
    pub unit_mask: [u64; 3],
    pub min_word: usize,
    pub max_word: usize,
    /// Indexed by `(local_word - min_word) * 64 + bit`
    pub bit_masks: Vec<[u64; 3]>,
}

impl FastAffineTable {
    fn build<'a, I: Iterator<Item = super::bus::Pins<'a>>>(
        out_pin: u32,
        out_bits: usize,
        forms: impl Fn() -> I,
    ) -> Option<Self> {
        if out_bits == 0 || out_bits > 192 {
            return None;
        }
        let total_pins: usize = forms().map(|f| f.len()).sum();
        if total_pins < 512 {
            return None;
        }
        let mut min_q = usize::MAX;
        let mut max_q = 0usize;
        // The scalar writer visits outputs in order. An intra-block dependency
        // needs that ordering and cannot be evaluated as one lookup.
        for (i, f) in forms().enumerate() {
            for &p in f.iter() {
                if p >= out_pin && (p - out_pin) < i as u32 {
                    return None;
                }
                if p > 0 {
                    let q = (p - 1) as usize;
                    min_q = min_q.min(q);
                    max_q = max_q.max(q);
                }
            }
        }
        if min_q == usize::MAX {
            return None;
        }
        let min_word = min_q >> 6;
        let max_word = max_q >> 6;
        let span_words = max_word - min_word + 1;
        if span_words > 64 {
            return None;
        }
        let mut unit_mask = [0u64; 3];
        let mut bit_masks = vec![[0u64; 3]; span_words * 64];
        for (out_i, f) in forms().enumerate() {
            let limb = out_i >> 6;
            let m = 1u64 << (out_i & 63);
            for &p in f.iter() {
                if p == 0 {
                    unit_mask[limb] ^= m;
                } else {
                    let q = (p - 1) as usize;
                    let idx = ((q >> 6) - min_word) * 64 + (q & 63);
                    bit_masks[idx][limb] ^= m;
                }
            }
        }
        Some(Self {
            out_pin,
            out_bits,
            unit_mask,
            min_word,
            max_word,
            bit_masks,
        })
    }
}

/// An addition operand assembled from up to two contiguous pin spans and a
/// constant mask. Common carry and partial-product buses fit in one machine word.
#[derive(Clone, Copy, Debug, Default)]
pub struct WordPart {
    pub pin: u32,
    pub bits: u8,
    pub shift: u8,
}
#[derive(Clone, Copy, Debug, Default)]
pub struct AddWord {
    pub parts: [WordPart; 2],
    pub unit: u64,
}
impl AddWord {
    fn plan(bus: &Bus, out_pin: u32) -> Option<Self> {
        if bus.len() > 64 || bus.is_empty() {
            return None;
        }
        let mut result = Self::default();
        let mut count = 0;
        for (i, form) in bus.iter().enumerate() {
            let (pin, invert) = AddChunk::operand(&form)?;
            result.unit |= u64::from(invert) << i;
            if pin == 0 {
                continue;
            }
            if pin >= out_pin && pin - out_pin < i as u32 {
                return None;
            }
            if count > 0 {
                let last: &mut WordPart = &mut result.parts[count - 1];
                if last.shift + last.bits == i as u8
                    && pin.checked_sub(u32::from(last.bits)) == Some(last.pin)
                {
                    last.bits += 1;
                    continue;
                }
            }
            *result.parts.get_mut(count)? = WordPart {
                pin,
                bits: 1,
                shift: i as u8,
            };
            count += 1;
        }
        Some(result)
    }
}

/// A contiguous input bit span with optional complements. Pin zero denotes a
/// pure constant; the mask is applied only when the circuit's affine unit is set.
#[derive(Clone, Debug)]
pub struct AddChunk {
    pub bits: u32,
    pub x_pin: u32,
    pub y_pin: u32,
    pub x_mask: u64,
    pub y_mask: u64,
}

impl AddChunk {
    fn operand(form: &[u32]) -> Option<(u32, bool)> {
        match form {
            [] => Some((0, false)),
            [0] => Some((0, true)),
            [p] => Some((*p, false)),
            [0, p] => Some((*p, true)),
            _ => None,
        }
    }

    fn plan(x: &Bus, y: &Bus, out_pin: u32) -> Option<Vec<Self>> {
        if x.len() < 8 || x.len() != y.len() {
            return None;
        }
        let mut chunks: Vec<Self> = Vec::new();
        for (i, (a, b)) in x.iter().zip(y.iter()).enumerate() {
            let (xp, xm) = Self::operand(&a)?;
            let (yp, ym) = Self::operand(&b)?;
            if [xp, yp]
                .into_iter()
                .any(|p| p >= out_pin && p - out_pin < i as u32)
            {
                return None;
            }
            if let Some(c) = chunks.last_mut() {
                let next = |start| if start == 0 { 0 } else { start + c.bits };
                if c.bits < 64 && xp == next(c.x_pin) && yp == next(c.y_pin) {
                    c.x_mask |= u64::from(xm) << c.bits;
                    c.y_mask |= u64::from(ym) << c.bits;
                    c.bits += 1;
                    continue;
                }
            }
            chunks.push(Self {
                bits: 1,
                x_pin: xp,
                y_pin: yp,
                x_mask: u64::from(xm),
                y_mask: u64::from(ym),
            });
        }
        (chunks.len() * 4 <= x.len()).then_some(chunks)
    }
}

/// Consecutive one-bit selects, most often carries. A select can read
/// the preceding result. Keep all three XOR forms in execution order,
/// using the same unsigned length and signed pin deltas as the matrices.
#[derive(Clone, Debug, Default)]
pub struct MuxBits {
    count: u32,
    data: Vec<u8>,
}

impl MuxBits {
    fn push(&mut self, dir: &[u32], x: &[u32], y: &[u32]) {
        use super::stored_matrix::put;
        let mut prev = 0;
        for form in [dir, x, y] {
            put(form.len() as u32, &mut self.data);
            for &p in form {
                let delta = p.wrapping_sub(prev) as i32;
                put(((delta as u32) << 1) ^ (delta >> 31) as u32, &mut self.data);
                prev = p;
            }
        }
        self.count += 1;
    }

    pub fn count(&self) -> usize {
        self.count as usize
    }

    pub(super) fn run(
        &self,
        dst: &mut [u64],
        read: impl Fn(&[u64], u32) -> u64,
        write: impl Fn(&mut [u64], u32, u64),
    ) {
        let mut data = super::stored_matrix::unpack(&self.data);
        for i in 0..self.count {
            let mut pin = 0u32;
            let [dir, x, y] = std::array::from_fn(|_| {
                let n = data.next().unwrap();
                let mut value = 0;
                for _ in 0..n {
                    let delta = data.next().unwrap();
                    pin = pin.wrapping_add((delta >> 1) ^ 0u32.wrapping_sub(delta & 1));
                    value ^= read(dst, pin);
                }
                value
            });
            write(dst, i, (y & dir) | (x & !dir));
        }
    }
}

#[derive(Clone, Debug)]
pub enum Step {
    Priv {
        out_pin: u32,
        bits: u32,
    },
    Product {
        out_pin: u32,
        a: Form,
        b: Form,
    },
    MuxBits {
        out_pin: u32,
        bits: MuxBits,
    },
    Mux {
        out_pin: u32,
        dir: Form,
        x: Bus,
        y: Bus,
        x_contig: Option<u32>,
        y_contig: Option<u32>,
    },
    Affine {
        out_pin: u32,
        vals: Bus,
    },
    AffineLookup(Vec<FastAffineTable>),
    ProductRun {
        out_pin: u32,
        x_pin: u32,
        bit_pin: u32,
        bits: u32,
    },
    /// Consecutive products whose operands all precede the first of them: output `i` is
    /// `a[i] * b[i]`. A level of a product tree or of a decoder is one of these.
    Products {
        out_pin: u32,
        a: Bus,
        b: Bus,
    },
    WordAdd {
        out_pin: u32,
        bits: u32,
        x: AddWord,
        y: AddWord,
    },
    PackedAdd {
        out_pin: u32,
        chunks: Vec<AddChunk>,
    },
    AddMasked {
        out_pin: u32,
        x: Bus,
        y: Bus,
        mask: Bus,
    },
    DivRemConst {
        quot_pin: u32,
        rem_pin: u32,
        width: u32,
        modulus: num_bigint::BigUint,
        x: Bus,
    },
    ProductDivRem {
        quot_pin: u32,
        rem_pin: u32,
        width: u32,
        modulus: num_bigint::BigUint,
        x: Bus,
        y: Bus,
    },
    /// The steps from here to the next `LateEnd` read only pins written before them or by
    /// themselves, and no step outside reads a pin they write. The witness writer may run
    /// them after the frame's other steps.
    LateBegin,
    LateEnd,
    /// Quotient (`width` bits) and remainder of `Σ coeffs[i]·xs[i]` by `modulus`, with the
    /// product of two values added to the sum if `product` is given.
    LinearDivRem {
        quot_pin: u32,
        rem_pin: u32,
        width: u32,
        modulus: num_bigint::BigUint,
        coeffs: Vec<num_bigint::BigUint>,
        xs: Vec<Bus>,
        product: Option<(Bus, Bus)>,
    },
    MersenneFold {
        out_pin: u32,
        in_pin: u32,
        in_bits: u32,
        k: u32,
    },
    FieldQuotient {
        out_pin: u32,
        width: u32,
        modulus: num_bigint::BigUint,
        x: Bus,
        y: Bus,
    },
    /// Euclid on (a - bω, k) in `Z[ω]`, where a² + ab + b² = modulus. Writes four short
    /// w_i as (E_i, e_i), w_i = 2E_i - (2^digits - 1) - e_i, with
    /// w_1 + λw_2 ≡ k(w_3 + λw_4) for the λ with a ≡ bλ.
    /// Babai rounding of (k, 0) in the basis (a, -b), (b, c) with ac + b² = modulus.
    BabaiSplit {
        out_pin: u32,
        half_digits: u32,
        modulus: num_bigint::BigUint,
        basis: [num_bigint::BigUint; 3],
        k: Bus,
    },
    ScalarSplit {
        out_pin: u32,
        digits: u32,
        basis: [num_bigint::BigUint; 2],
        k: Bus,
    },
    /// `[k]P` on a curve y² = x³ + b over the prime field `modulus`, x then y. The
    /// identity is (0, 0).
    PointMul {
        out_pin: u32,
        width: u32,
        modulus: num_bigint::BigUint,
        k: Bus,
        p: Bus,
    },
    SubExact {
        out_pin: u32,
        x: Bus,
        y: Bus,
    },
    WriteIf {
        dst_pin: u32,
        guard: Form,
        vals: Bus,
    },
    Call {
        site_idx: u32,
    },
}

#[derive(Clone, Debug)]
pub struct ChipDef {
    pub name: String,
    pub is_blake3: bool,
    pub is_blake3_xof: bool,
    /// The BLAKE2 compression this frame runs, if it is one of the two.
    pub blake2: Option<super::blake2::Blake2Chip>,
    pub used_words: usize,
    pub word_stride_log: u32,
    pub packet_log: u32,
    pub input_bits: usize,
    pub local_bits: usize,
    pub priv_slots: usize,
    pub priv_slot_bits: Vec<usize>,
    /// `Some(start_pin)` when `output` is a contiguous single-pin bus `[start_pin .. start_pin + output.len()]`.
    pub output_start_pin: Option<u32>,
    /// The first pin and the count of the leading output bits that are consecutive pins.
    pub output_pins: (u32, usize),
    pub local_a: StoredCsr,
    pub local_b: StoredCsr,
    pub local_c: StoredCsr,
    pub structured: StoredBody,
    pub output: Bus,
    pub calls: Vec<CallSite>,
    pub steps: Vec<Step>,
}

impl ChipDef {
    #[inline]
    pub fn word_stride(&self) -> usize {
        1usize << self.word_stride_log
    }

    #[inline]
    pub fn packets(&self) -> usize {
        1usize << self.packet_log
    }

    /// The pin of output bit `start`, if the `len` bits from it are consecutive pins. A frame
    /// that keeps part of its output as XOR forms, as the BLAKE2 frames do past their node,
    /// still returns the rest by whole words.
    #[inline]
    pub fn output_span(&self, start: usize, len: usize) -> Option<u32> {
        let (first, run) = self.output_pins;
        (len != 0 && start + len <= run).then(|| first + start as u32)
    }
}

/// A chip definition without its matrices and steps: what places and wires its frames.
pub(super) struct DefHead {
    name: String,
    is_blake3: bool,
    is_blake3_xof: bool,
    pub used_words: usize,
    pub word_stride_log: u32,
    packet_log: u32,
    pub input_bits: usize,
    pub local_bits: usize,
    priv_slots: usize,
    priv_slot_bits: Vec<usize>,
    output_start_pin: Option<u32>,
    output_pins: (u32, usize),
    pub output: Bus,
    pub calls: Vec<CallSite>,
}

/// What the copy walk reads of a circuit, available before its matrices and steps.
pub(super) struct CopyShape<'a> {
    pub defs: &'a [DefHead],
    pub nodes: &'a Invocations,
    pub groups: &'a [ChipGroup],
    pub group_of_chip: &'a [Option<usize>],
    pub whole_ports: usize,
}

#[derive(Clone, Copy, Debug)]
pub struct ChipGroup {
    pub chip_idx: usize,
    pub invocations: usize,
    pub word_base: usize,
    pub packet_base: usize,
}

#[derive(Clone, Debug)]
pub struct InvNode {
    pub chip_idx: usize,
    pub inv_idx: usize,
    pub child_nodes: Vec<u32>,
}

#[derive(Clone, Copy, Debug)]
pub struct BitRun {
    /// Identifier shared by runs with the same bit mapping in this layout.
    pub shared_shape: Option<std::num::NonZeroU16>,
    pub word: u32,
    pub src_bit: u8,
    pub dst_lane: u8,
    pub len: u8,
}

#[derive(Clone, Copy, Debug)]
pub struct Port<'a> {
    pub const_mask: u64,
    pub words: &'a [u32],
    pub runs: PortRuns<'a>,
}

#[derive(Debug, Clone, Copy)]
pub(super) struct RunShape {
    pub(super) bits: [u8; 3],
    shared: [Option<std::num::NonZeroU16>; 2],
}
impl RunShape {
    fn key(&self, parity: usize) -> [u8; 3] {
        let [src, dst, len] = self.bits;
        [src + (64 * parity) as u8, dst, len]
    }
    fn at(&self, word: u32) -> BitRun {
        let [src_bit, dst_lane, len] = self.bits;
        BitRun {
            word,
            src_bit,
            dst_lane,
            len,
            shared_shape: self.shared[(word % 2) as usize],
        }
    }
}
#[derive(Debug, Clone, Copy)]
pub struct PortRuns<'a> {
    pub(super) shapes: &'a [RunShape],
    pub(super) words: &'a [u32],
    pub(super) bases: &'a [u32],
}
impl PortRuns<'_> {
    pub fn iter(&self) -> impl ExactSizeIterator<Item = BitRun> {
        self.shapes.iter().zip(self.words).map(|(s, &w)| {
            s.at(if self.bases.is_empty() {
                w
            } else {
                super::copy_walk::resolve(w, self.bases)
            })
        })
    }
}

#[derive(Clone, Debug, Default)]
pub struct PortTable {
    pub(crate) walk: Option<super::copy_walk::CopyWalk>,
    // The sentinel at index zero makes each port a pair of adjacent boundaries.
    ends: Vec<[u32; 2]>,
    words: Vec<u32>,
    run_words: Vec<u32>,
    pub(super) patterns: Vec<Box<[RunShape]>>,
    pub(super) port_patterns: Vec<u32>,
    // Constant masks are sparse. Keep the common all-zero case allocation free.
    masks: Vec<(u32, u64)>,
}
#[derive(Default)]
pub(super) struct PatternIds {
    ids: std::collections::HashMap<Vec<[u8; 3]>, u32>,
}
impl PatternIds {
    pub(super) fn intern(&mut self, bits: &[[u8; 3]]) -> u32 {
        if let Some(&id) = self.ids.get(bits) {
            return id;
        }
        let id = self.ids.len() as u32;
        self.ids.insert(bits.to_vec(), id);
        id
    }
    pub(super) fn finish(self) -> Vec<Box<[RunShape]>> {
        let mut patterns = vec![Box::default(); self.ids.len()];
        for (bits, id) in self.ids {
            patterns[id as usize] = bits
                .into_iter()
                .map(|bits| RunShape {
                    bits,
                    shared: [None; 2],
                })
                .collect();
        }
        patterns
    }
}

#[derive(Default)]
struct FlatPorts {
    table: PortTable,
    patterns: PatternIds,
    shape: Vec<[u8; 3]>,
}
impl FlatPorts {
    fn push(
        &mut self,
        mask: u64,
        words: &[u32],
        runs: impl Iterator<Item = BitRun>,
    ) -> Result<(), String> {
        let t = &mut self.table;
        if t.ends.is_empty() {
            t.ends.push([0, 0]);
        }
        if mask != 0 {
            t.masks.push((t.port_patterns.len() as u32, mask));
        }
        t.words.extend_from_slice(words);
        self.shape.clear();
        for r in runs {
            self.shape.push([r.src_bit, r.dst_lane, r.len]);
            t.run_words.push(r.word);
        }
        t.port_patterns.push(self.patterns.intern(&self.shape));
        t.ends.push([
            t.words
                .len()
                .try_into()
                .map_err(|_| "too many copy words")?,
            t.run_words
                .len()
                .try_into()
                .map_err(|_| "too many copy runs")?,
        ]);
        Ok(())
    }
    fn finish(mut self) -> PortTable {
        self.table.patterns = self.patterns.finish();
        self.table.words.shrink_to_fit();
        self.table.run_words.shrink_to_fit();
        self.table
    }
}
impl PortTable {
    pub(super) fn generated(
        walk: super::copy_walk::CopyWalk,
        patterns: Vec<Box<[RunShape]>>,
    ) -> Self {
        Self {
            walk: Some(walk),
            patterns,
            ..Default::default()
        }
    }

    pub fn len(&self) -> usize {
        self.walk
            .as_ref()
            .map_or_else(|| self.ends.len().saturating_sub(1), |w| w.len())
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    /// Iterate compiled copy columns when the layout supports a compact traversal.
    pub fn columns(
        &self,
    ) -> Option<impl ExactSizeIterator<Item = (super::CopyColumn, super::ColumnUses<'_>)>> {
        let walk = self.walk.as_ref()?;
        let count = walk.columns()?.len();
        Some((0..count).map(move |index| walk.column(index)))
    }
    pub fn visit_words(&self, mut visit: impl FnMut(u32)) {
        if let Some(walk) = &self.walk {
            walk.visit_words(visit);
        } else {
            for &w in self.words.iter().chain(&self.run_words) {
                visit(w);
            }
        }
    }
    pub fn iter(&self) -> impl ExactSizeIterator<Item = Port<'_>> {
        self.range(0..self.len())
    }
    pub(crate) fn range(
        &self,
        indices: std::ops::Range<usize>,
    ) -> impl ExactSizeIterator<Item = Port<'_>> {
        let mut next = self
            .masks
            .partition_point(|&(i, _)| (i as usize) < indices.start);
        let mut batch = self.walk.as_ref().map_or(0, |w| w.cursor(indices.start));
        indices.map(move |i| {
            if let Some(w) = &self.walk {
                return w.port(i, &mut batch, &self.patterns).as_port();
            }
            let [w, r] = self.ends[i];
            let [end_w, end_r] = self.ends[i + 1];
            let const_mask = if let Some(&(idx, v)) = self.masks.get(next)
                && idx as usize == i
            {
                next += 1;
                v
            } else {
                0
            };
            Port {
                const_mask,
                words: &self.words[w as usize..end_w as usize],
                runs: PortRuns {
                    bases: &[],
                    shapes: &self.patterns[self.port_patterns[i] as usize],
                    words: &self.run_words[r as usize..end_r as usize],
                },
            }
        })
    }
}

/// Repeated unaligned wire slices use the same 128-bit lane profile at
/// different words. Identify them once on load, independently of challenges.
fn index_copy_shapes(ports: &mut PortTable) -> Vec<[u8; 3]> {
    let mut counts = std::collections::BTreeMap::new();
    let start = ports.walk.as_ref().map_or(0, |walk| walk.whole_ports());
    for port in ports.range(start..ports.len()) {
        for run in port.runs.iter() {
            if matches!(run.len, 16 | 32 | 64) && (run.src_bit | run.dst_lane) % run.len == 0 {
                continue;
            }
            let key = [
                run.src_bit + (64 * (run.word % 2)) as u8,
                run.dst_lane,
                run.len,
            ];
            *counts.entry(key).or_insert(0usize) += 1;
        }
    }
    // Amortize the transposition and basis table over recurring runs.
    let shapes: Vec<_> = counts
        .into_iter()
        .filter(|&(_, n)| n >= 128)
        .map(|(s, _)| s)
        .take(u16::MAX as usize)
        .collect();
    for shape in ports.patterns.iter_mut().flat_map(|p| p.iter_mut()) {
        shape.shared = std::array::from_fn(|parity| {
            shapes
                .binary_search(&shape.key(parity))
                .ok()
                .and_then(|i| std::num::NonZeroU16::new((i + 1) as u16))
        });
    }
    shapes
}

#[derive(Clone, Debug)]
pub struct CircuitLayout {
    pub(crate) extra_copy_shapes: Vec<[u8; 3]>,
    pub public_words: usize,
    pub word_log: u32,
    pub packet_log: u32,
    pub port_log: u32,
    pub whole_ports: usize,
    pub run_ports: usize,
    pub scalar_copy_eq: usize,
    pub defs: Vec<ChipDef>,
    pub group_of_chip: Vec<Option<usize>>,
    pub groups: Vec<ChipGroup>,
    pub nodes: Invocations,
    pub ports: PortTable,
}

impl CircuitLayout {
    #[inline]
    pub(crate) fn verifier_dimensions(&self) -> (usize, usize, usize) {
        (
            self.packet_log as usize,
            self.port_log as usize,
            self.public_words,
        )
    }

    /// Check that all three operand programs are available. Loading already
    /// compiles them. Existing callers can still request explicit preparation.
    pub fn prepare_operand_programs(&self) {
        for chip in &self.defs {
            for side in [&chip.local_a, &chip.local_b, &chip.local_c] {
                side.forward();
            }
        }
    }

    #[inline]
    pub fn num_words(&self) -> usize {
        1usize << self.word_log
    }

    #[inline]
    pub fn num_packets(&self) -> usize {
        1usize << self.packet_log
    }

    #[inline]
    pub fn num_ports(&self) -> usize {
        1usize << self.port_log
    }

    /// Evaluate all `2 ^ packet_log` 64-bit R1CS operand packets `(Az, Bz, Cz)` into caller-supplied
    /// slices (`len == 2 ^ packet_log`), parallelizing `blake3Compress` and the BLAKE2 frames
    /// across Rayon threads when `parallel`.
    pub fn eval_abc_into(
        &self,
        witness: &[u64],
        a: &mut [u64],
        b: &mut [u64],
        c: &mut [u64],
        parallel: bool,
    ) {
        assert_eq!(witness.len(), self.num_words());
        let num_pkts = self.num_packets();
        assert_eq!(a.len(), num_pkts);
        assert_eq!(b.len(), num_pkts);
        assert_eq!(c.len(), num_pkts);
        a.fill(0);
        b.fill(0);
        c.fill(0);
        let unit = witness[0] & 1;

        for g in &self.groups {
            let chip = &self.defs[g.chip_idx];
            let base = g.word_base;
            let stride = chip.word_stride();
            let pkts = chip.packets();
            let total = g.invocations * pkts;
            let a_slice = &mut a[g.packet_base..g.packet_base + total];
            let b_slice = &mut b[g.packet_base..g.packet_base + total];
            let c_slice = &mut c[g.packet_base..g.packet_base + total];
            if chip.is_blake3 {
                if parallel && g.invocations >= 16 && rayon::current_num_threads() > 1 {
                    let batch = 8usize;
                    a_slice
                        .par_chunks_mut(batch * pkts)
                        .zip(b_slice.par_chunks_mut(batch * pkts))
                        .zip(c_slice.par_chunks_mut(batch * pkts))
                        .enumerate()
                        .for_each(|(bi, ((ac, bc), cc))| {
                            let inv_base = bi * batch;
                            let count = ac.len() / pkts;
                            for local in 0..count {
                                let inv = inv_base + local;
                                let w_base = base + inv * stride;
                                let p_off = local * pkts;
                                eval_blake3_abc_inv(
                                    &witness[w_base..w_base + 186],
                                    unit,
                                    &mut ac[p_off..p_off + pkts],
                                    &mut bc[p_off..p_off + pkts],
                                    &mut cc[p_off..p_off + pkts],
                                );
                            }
                        });
                } else {
                    for inv in 0..g.invocations {
                        let w_base = base + inv * stride;
                        let p_off = inv * pkts;
                        eval_blake3_abc_inv(
                            &witness[w_base..w_base + 186],
                            unit,
                            &mut a_slice[p_off..p_off + pkts],
                            &mut b_slice[p_off..p_off + pkts],
                            &mut c_slice[p_off..p_off + pkts],
                        );
                    }
                }
                continue;
            }
            if let Some(blake2) = chip.blake2 {
                blake2.eval_abc_frames(
                    witness,
                    base,
                    stride,
                    unit != 0,
                    pkts,
                    a_slice,
                    b_slice,
                    c_slice,
                    parallel,
                );
                continue;
            }
            if g.invocations >= super::sliced::BATCH {
                // All invocations of the frame, 64 at a time, each row for all of them at once.
                let lanes = super::sliced::BATCH;
                let run = |batch: usize, ac: &mut [u64], bc: &mut [u64], cc: &mut [u64]| {
                    let first = base + batch * lanes * stride;
                    super::sliced::eval_abc(chip, witness, first, stride, unit, ac, bc, cc);
                };
                if parallel && rayon::current_num_threads() > 1 {
                    a_slice
                        .par_chunks_mut(lanes * pkts)
                        .zip(b_slice.par_chunks_mut(lanes * pkts))
                        .zip(c_slice.par_chunks_mut(lanes * pkts))
                        .enumerate()
                        .for_each(|(batch, ((ac, bc), cc))| run(batch, ac, bc, cc));
                } else {
                    a_slice
                        .chunks_mut(lanes * pkts)
                        .zip(b_slice.chunks_mut(lanes * pkts))
                        .zip(c_slice.chunks_mut(lanes * pkts))
                        .enumerate()
                        .for_each(|(batch, ((ac, bc), cc))| run(batch, ac, bc, cc));
                }
                continue;
            }
            let body = chip.structured.plan();
            if parallel && rayon::current_num_threads() > 1 && g.invocations >= 8 {
                let batch = (g.invocations / 16).clamp(1, 4);
                a_slice
                    .par_chunks_mut(batch * pkts)
                    .zip(b_slice.par_chunks_mut(batch * pkts))
                    .zip(c_slice.par_chunks_mut(batch * pkts))
                    .enumerate()
                    .for_each(|(bi, ((ac, bc), cc))| {
                        let inv_base = bi * batch;
                        let count = ac.len() / pkts;
                        for local in 0..count {
                            let inv = inv_base + local;
                            let w_base = base + inv * stride;
                            let p_off = local * pkts;
                            eval_structured_side_packets(
                                &body.a,
                                witness,
                                unit,
                                w_base,
                                &mut ac[p_off..p_off + pkts],
                            );
                            eval_structured_side_packets(
                                &body.b,
                                witness,
                                unit,
                                w_base,
                                &mut bc[p_off..p_off + pkts],
                            );
                            eval_structured_side_packets(
                                &body.c,
                                witness,
                                unit,
                                w_base,
                                &mut cc[p_off..p_off + pkts],
                            );
                        }
                    });
            } else if parallel && rayon::current_num_threads() > 1 && pkts >= 64 {
                let eval_side_all = |st: &StructuredSide, dst: &mut [u64]| {
                    dst.par_chunks_exact_mut(pkts)
                        .enumerate()
                        .for_each(|(inv, out_pkt)| {
                            let w_base = base + inv * stride;
                            eval_structured_side_packets(st, witness, unit, w_base, out_pkt);
                        });
                };
                rayon::join(
                    || eval_side_all(&body.a, a_slice),
                    || {
                        rayon::join(
                            || eval_side_all(&body.b, b_slice),
                            || eval_side_all(&body.c, c_slice),
                        );
                    },
                );
            } else {
                for inv in 0..g.invocations {
                    let w_base = base + inv * stride;
                    let p_off = inv * pkts;
                    eval_structured_side_packets(
                        &body.a,
                        witness,
                        unit,
                        w_base,
                        &mut a_slice[p_off..p_off + pkts],
                    );
                    eval_structured_side_packets(
                        &body.b,
                        witness,
                        unit,
                        w_base,
                        &mut b_slice[p_off..p_off + pkts],
                    );
                    eval_structured_side_packets(
                        &body.c,
                        witness,
                        unit,
                        w_base,
                        &mut c_slice[p_off..p_off + pkts],
                    );
                }
            }
        }
    }

    /// Evaluate all `2 ^ packet_log` 64-bit R1CS operand packets `(Az, Bz, Cz)` on 1 thread.
    /// Uses `O(1)` 32-bit word-parallel carry evaluation on `blake3Compress` (`92%–98%` of packets).
    pub fn eval_abc(&self, witness: &[u64]) -> (Vec<u64>, Vec<u64>, Vec<u64>) {
        let num_pkts = self.num_packets();
        let mut a = vec![0u64; num_pkts];
        let mut b = vec![0u64; num_pkts];
        let mut c = vec![0u64; num_pkts];
        self.eval_abc_into(witness, &mut a, &mut b, &mut c, false);
        (a, b, c)
    }

    /// Ground-truth check of `Instance.Satisfies` matching `lean/Model.lean` bit-for-bit.
    pub fn check_satisfies(&self, pub_words: &[u64], witness: &[u64]) -> Result<(), String> {
        if pub_words.len() != self.public_words {
            return Err(format!(
                "pub_words length {} != expected {}",
                pub_words.len(),
                self.public_words
            ));
        }
        if witness.len() != self.num_words() {
            return Err(format!(
                "witness length {} != expected {}",
                witness.len(),
                self.num_words()
            ));
        }
        if self.public_words == 0 || self.public_words > self.num_words() {
            return Err("invalid public_words domain".to_owned());
        }
        if (witness[0] & 1) != 1 {
            return Err("PublicHolds failed: witness bit (0, 0) != 1".to_owned());
        }
        for i in 0..self.public_words {
            if witness[i] != pub_words[i] {
                return Err(format!(
                    "PublicHolds failed at word {i}: got 0x{:016x}, expected 0x{:016x}",
                    witness[i], pub_words[i]
                ));
            }
        }

        let (a, b, c) = self.eval_abc(witness);
        for r in 0..self.num_packets() {
            let lhs = a[r] & b[r];
            let rhs = c[r];
            if lhs != rhs {
                let bad_lane = (lhs ^ rhs).trailing_zeros();
                let group_info = self
                    .groups
                    .iter()
                    .find(|g| {
                        let pkts = self.defs[g.chip_idx].packets();
                        r >= g.packet_base && r < g.packet_base + g.invocations * pkts
                    })
                    .map(|g| {
                        let chip = &self.defs[g.chip_idx];
                        let rel = r - g.packet_base;
                        format!(
                            "chip '{}' inv {} local_pkt {} eq {}",
                            chip.name,
                            rel / chip.packets(),
                            rel % chip.packets(),
                            64 * (rel % chip.packets()) + bad_lane as usize
                        )
                    })
                    .unwrap_or_else(|| "unmapped packet".to_owned());
                return Err(format!(
                    "R1CS packet {r} lane {bad_lane} failed ({group_info}): (0x{:016x} & 0x{:016x}) != 0x{:016x}",
                    a[r], b[r], c[r]
                ));
            }
        }

        for (p_idx, port) in self.ports.iter().enumerate() {
            let parity = eval_port(witness, port);
            if parity != 0 {
                let lane = parity.trailing_zeros();
                return Err(format!(
                    "Copy port {p_idx} lane {lane} failed: parity = 0x{parity:016x}",
                    parity = parity
                ));
            }
        }

        Ok(())
    }
}

/// Evaluate one 64-bit Copy `Port` (`Dz[p]`), matching `Port.toPacketRow` in `lean/Model.lean`.
#[inline]
pub fn eval_port(witness: &[u64], port: Port<'_>) -> u64 {
    let unit = witness[0] & 1;
    let mut acc = if unit != 0 { port.const_mask } else { 0 };
    for &w in port.words {
        acc ^= witness[w as usize];
    }
    for r in port.runs.iter() {
        let mask = if r.len >= 64 {
            u64::MAX
        } else {
            (1u64 << r.len) - 1
        };
        let slice = (witness[r.word as usize] >> r.src_bit) & mask;
        acc ^= slice << r.dst_lane;
    }
    acc
}
