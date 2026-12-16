//! Witness generation for IWK1 kernels.
//!
//! Each invocation binds its public and private inputs, runs a chip's steps
//! and copies the returned bits back to its caller. Independent frame instances
//! can be filled in batches once the walk has computed their outputs.
//!
//! This module owns the layout and word operations. The frame interpreter is
//! in execution.rs, batching in deferred.rs and arithmetic hints in hints.rs.
//! The BLAKE3 writer handles single compressions and four-way NEON batches.

mod blake3;
mod deferred;
mod execution;
mod hints;

use crate::F128;
use crate::r1cs::bus::read_chunk;
use crate::r1cs::circuit::{ArgSpan, Bus, ChipDef, CircuitLayout, FastAffineTable, Step};
pub use blake3::{
    fill_blake3_compress_4x, fill_blake3_compress_words, fill_blake3_compress_xof_words,
};
use deferred::Deferral;
use execution::exec_node;

/// Witness adapter for a verifier-selected relation. The algebraic prover
/// accepts the same public layout regardless of how private inputs are encoded.
pub trait WitnessGenerator: Sync {
    fn fill(&self, public: &[u64], private: &[u8], witness: &mut [u64]) -> Result<(), String>;
}

impl WitnessGenerator for super::circuit::KernelCircuit {
    fn fill(&self, public: &[u64], private: &[u8], witness: &mut [u64]) -> Result<(), String> {
        generate_kernel_witness_into(self.layout(), public, private, witness)
    }
}

/// Every frame uses its circuit address directly. The public input is
/// virtual when the backing word contains outer masks in the prefix.
#[derive(Clone, Copy)]
pub struct WitnessView<'a> {
    public: &'a [F128],
    pub(crate) values: &'a [F128],
}

impl<'a> WitnessView<'a> {
    /// Standalone IWK1 witnesses include the public prefix in the slice.
    pub fn dense(values: &'a [F128]) -> Self {
        Self {
            values,
            public: &[],
        }
    }

    pub(crate) fn committed(values: &'a [F128], public: &'a [F128]) -> Self {
        Self { values, public }
    }

    #[inline]
    pub fn pair(self, m: usize) -> F128 {
        if m < self.public.len() {
            self.public[m]
        } else {
            self.values[m]
        }
    }

    pub(crate) fn frame_words(self, base: usize, used: usize) -> &'a [u64] {
        debug_assert!(base >= 2 * self.public.len() || used == 0);
        &F128::words(self.values)[base..base + used]
    }
}

/// Pack `2 * N` 64-bit witness words into `N` `F128` elements (`lo = w[2*m], hi = w[2*m + 1]`).
pub fn pack_witness_f128(witness: &[u64]) -> Vec<F128> {
    assert_eq!(witness.len() & 1, 0);
    let n = witness.len() / 2;
    let mut out = Vec::with_capacity(n);
    let mut m = 0usize;
    while m < n {
        out.push(F128::new(witness[2 * m], witness[2 * m + 1]));
        m += 1;
    }
    out
}

/// Standalone evaluation of the exported relation, including its public input.
pub fn generate_kernel_witness_into(
    circuit: &CircuitLayout,
    public: &[u64],
    private: &[u8],
    witness: &mut [u64],
) -> Result<(), String> {
    witness.fill(0);
    write_private(circuit, public, private, witness)?;
    witness[..public.len()].copy_from_slice(public);
    Ok(())
}

#[derive(Clone, Copy)]
struct FrameWriter {
    unit: u64,
    words: bool,
}

impl FrameWriter {
    fn frame(self, circuit: &CircuitLayout, node_idx: usize) -> usize {
        let node = circuit.nodes.frame(node_idx);
        let group = &circuit.groups[circuit.group_of_chip[node.chip_idx].unwrap()];
        group.word_base + node.inv_idx * circuit.defs[node.chip_idx].word_stride()
    }
}

/// A newly allocated committed word already has zeros in every live frame.
/// The caller may populate the disjoint mask slots before this walk.
pub(crate) fn write_private(
    circuit: &CircuitLayout,
    public: &[u64],
    private: &[u8],
    witness: &mut [u64],
) -> Result<(), String> {
    if witness.len() != circuit.num_words()
        || public.len() != circuit.public_words
        || public.is_empty()
        || public.len() > witness.len()
    {
        return Err("invalid witness dimensions".into());
    }
    let writer = FrameWriter {
        unit: public[0] & 1,
        words: true,
    };
    let base = writer.frame(circuit, 0);
    let n = circuit.defs[circuit.nodes.frame(0).chip_idx].input_bits;
    if n.div_ceil(64) + 1 != circuit.public_words {
        return Err("standalone root input width does not match public word count".into());
    }
    let dst = &mut witness[base..base + n.div_ceil(64)];
    dst.copy_from_slice(&public[1..]);
    if n % 64 != 0 {
        dst[n / 64] &= (1 << (n % 64)) - 1;
    }
    run_root(circuit, witness, private, writer, base)
}

fn run_root(
    circuit: &CircuitLayout,
    witness: &mut [u64],
    priv_stream: &[u8],
    writer: FrameWriter,
    base: usize,
) -> Result<(), String> {
    let mut cursor = 0usize;
    let mut deferred = Deferral::new(circuit);
    exec_node(
        circuit,
        0,
        witness,
        priv_stream,
        &mut cursor,
        writer,
        base,
        &mut deferred,
    )?;
    deferred.finish(circuit, witness, writer.unit != 0)?;
    if cursor != priv_stream.len() {
        return Err(format!(
            "private witness stream length mismatch: consumed {cursor} bytes out of {}",
            priv_stream.len()
        ));
    }
    Ok(())
}

#[inline]
fn get_pin(unit: u64, witness: &[u64], w_base: usize, pin: u32) -> bool {
    if pin == 0 {
        unit != 0
    } else {
        let q = (pin - 1) as usize;
        ((witness[w_base + (q >> 6)] >> (q & 63)) & 1) != 0
    }
}

#[inline]
fn set_pin(witness: &mut [u64], w_base: usize, pin: u32, val: bool) {
    debug_assert!(pin > 0);
    let q = (pin - 1) as usize;
    let mask = 1u64 << (q & 63);
    let slot = &mut witness[w_base + (q >> 6)];
    if val {
        *slot |= mask;
    } else {
        *slot &= !mask;
    }
}

#[inline]
fn eval_form(unit: u64, witness: &[u64], w_base: usize, form: &[u32]) -> bool {
    let mut acc = false;
    for &p in form {
        acc ^= get_pin(unit, witness, w_base, p);
    }
    acc
}

#[inline]
fn copy_bit_span(
    witness: &mut [u64],
    src_base: usize,
    mut s_bit: usize,
    dst_base: usize,
    mut d_bit: usize,
    mut rem: usize,
) {
    if (s_bit & 63) == 0 && (d_bit & 63) == 0 && (rem & 63) == 0 {
        let sw = src_base + (s_bit >> 6);
        let dw = dst_base + (d_bit >> 6);
        for k in 0..(rem >> 6) {
            witness[dw + k] = witness[sw + k];
        }
        return;
    }
    while rem > 0 {
        let s_off = s_bit & 63;
        let d_off = d_bit & 63;
        let take = rem.min(64 - s_off).min(64 - d_off);
        let mask = if take == 64 {
            u64::MAX
        } else {
            (1u64 << take) - 1
        };
        let val = (witness[src_base + (s_bit >> 6)] >> s_off) & mask;
        let d_slot = &mut witness[dst_base + (d_bit >> 6)];
        *d_slot = (*d_slot & !(mask << d_off)) | (val << d_off);
        s_bit += take;
        d_bit += take;
        rem -= take;
    }
}

#[inline]
fn fill_bit_span(
    witness: &mut [u64],
    dst_base: usize,
    mut d_bit: usize,
    mut rem: usize,
    one: bool,
) {
    while rem > 0 {
        let d_off = d_bit & 63;
        let take = rem.min(64 - d_off);
        let mask = if take == 64 {
            u64::MAX
        } else {
            (1u64 << take) - 1
        };
        let d_slot = &mut witness[dst_base + (d_bit >> 6)];
        if one {
            *d_slot |= mask << d_off;
        } else {
            *d_slot &= !(mask << d_off);
        }
        d_bit += take;
        rem -= take;
    }
}

#[inline]
fn copy_priv_span(
    witness: &mut [u64],
    bytes: &[u8],
    mut s_bit: usize,
    dst_base: usize,
    mut d_bit: usize,
    mut rem: usize,
) {
    if (s_bit & 7) == 0 && (d_bit & 63) == 0 && (rem & 63) == 0 {
        let mut b_off = s_bit >> 3;
        let dw = dst_base + (d_bit >> 6);
        for k in 0..(rem >> 6) {
            witness[dw + k] = u64::from_le_bytes(bytes[b_off..b_off + 8].try_into().unwrap());
            b_off += 8;
        }
        return;
    }
    while rem > 0 {
        let b_off = s_bit & 7;
        let d_off = d_bit & 63;
        let take = rem.min(8 - b_off).min(64 - d_off);
        let mask = (1u64 << take) - 1;
        let val = ((bytes[s_bit >> 3] >> b_off) as u64) & mask;
        let d_slot = &mut witness[dst_base + (d_bit >> 6)];
        *d_slot = (*d_slot & !(mask << d_off)) | (val << d_off);
        s_bit += take;
        d_bit += take;
        rem -= take;
    }
}

#[inline]
fn eval_fast_affine(unit: u64, witness: &mut [u64], w_base: usize, ft: &FastAffineTable) {
    let mut acc = if unit != 0 { ft.unit_mask } else { [0u64; 3] };
    for lw in ft.min_word..=ft.max_word {
        let mut word = witness[w_base + lw];
        let row_base = (lw - ft.min_word) * 64;
        while word != 0 {
            let b = word.trailing_zeros() as usize;
            let m = ft.bit_masks[row_base + b];
            acc[0] ^= m[0];
            acc[1] ^= m[1];
            acc[2] ^= m[2];
            word &= word - 1;
        }
    }
    write_affine_output(witness, w_base, ft.out_pin, ft.out_bits, acc);
}

fn write_affine_output(witness: &mut [u64], base: usize, pin: u32, len: usize, values: [u64; 3]) {
    for (k, bits) in values.into_iter().enumerate().take(len.div_ceil(64)) {
        let width = (len - 64 * k).min(64) as u32;
        write_chunk(witness, base, pin + (64 * k) as u32, width, bits);
    }
}

#[inline]
fn take_bytes<'a>(stream: &'a [u8], cursor: &mut usize, n: usize) -> Result<&'a [u8], String> {
    if *cursor + n > stream.len() {
        return Err(format!(
            "private stream underflow at byte {} (+{n} > {})",
            *cursor,
            stream.len()
        ));
    }
    let slice = &stream[*cursor..*cursor + n];
    *cursor += n;
    Ok(slice)
}

fn populate_callee_inputs<'a>(
    circuit: &CircuitLayout,
    node_idx: usize,
    w_base: usize,
    s_idx: usize,
    witness: &mut [u64],
    priv_slots: &mut [Option<&'a [u8]>],
    priv_stream: &'a [u8],
    cursor: &mut usize,
    writer: FrameWriter,
    callee_base: usize,
) -> Result<(), String> {
    let unit = writer.unit;
    let node = circuit.nodes.frame(node_idx);
    let chip = &circuit.defs[node.chip_idx];
    let site = &chip.calls[s_idx];
    let child_node_idx = node.child_nodes[s_idx] as usize;
    let child_node = circuit.nodes.frame(child_node_idx);
    let callee = &circuit.defs[child_node.chip_idx];

    let mut dst_bit = 0usize;
    let mut runs = site.arg_runs.iter().peekable();
    let mut spans = site.arg_spans.iter().enumerate();
    while let Some((span_idx, sp)) = spans.next() {
        // Adjacent constants and forms are one bus, written a word at a time.
        if writer.words
            && let Some(run) = runs.next_if(|run| run.first as usize == span_idx)
        {
            let len = run.bus.len();
            copy_bus(
                witness,
                unit,
                &run.bus,
                w_base,
                0,
                len,
                callee_base,
                dst_bit,
            );
            dst_bit += len;
            if run.spans > 1 {
                spans.nth(run.spans as usize - 2);
            }
            continue;
        }
        match sp {
            ArgSpan::Zero { len } => {
                // `witness` starts zeroed (`fill_bit_span` not needed unless overwritten, which inputs never are)
                dst_bit += *len as usize;
            }
            ArgSpan::One { len } => {
                let l = *len as usize;
                if unit != 0 {
                    fill_bit_span(witness, callee_base, dst_bit, l, true);
                }
                dst_bit += l;
            }
            ArgSpan::Pins { start_pin, len } => {
                let l = *len as usize;
                copy_bit_span(
                    witness,
                    w_base,
                    (*start_pin - 1) as usize,
                    callee_base,
                    dst_bit,
                    l,
                );
                dst_bit += l;
            }
            ArgSpan::Priv {
                slot,
                start_bit,
                len,
            } => {
                let s = *slot as usize;
                let bytes = match priv_slots[s] {
                    Some(b) => b,
                    None => {
                        let sb = chip.priv_slot_bits[s];
                        let slice = take_bytes(priv_stream, cursor, sb / 8)?;
                        priv_slots[s] = Some(slice);
                        slice
                    }
                };
                let l = *len as usize;
                copy_priv_span(witness, bytes, *start_bit as usize, callee_base, dst_bit, l);
                dst_bit += l;
            }
            ArgSpan::ChildOut {
                call_idx,
                start_bit,
                len,
            } => {
                let prev_node_idx = node.child_nodes[*call_idx as usize] as usize;
                let prev_node = circuit.nodes.frame(prev_node_idx);
                let prev_def = &circuit.defs[prev_node.chip_idx];
                let prev_base = writer.frame(circuit, prev_node_idx);
                let l = *len as usize;
                if let Some(pin) = prev_def.output_span(*start_bit as usize, l) {
                    copy_bit_span(
                        witness,
                        prev_base,
                        (pin - 1) as usize,
                        callee_base,
                        dst_bit,
                        l,
                    );
                } else if writer.words {
                    let (bus, sb) = (&prev_def.output, *start_bit as usize);
                    copy_bus(witness, unit, bus, prev_base, sb, l, callee_base, dst_bit);
                } else {
                    let sb = *start_bit as usize;
                    for k in 0..l {
                        let v = eval_form(unit, witness, prev_base, &prev_def.output.form(sb + k));
                        set_pin(witness, callee_base, (dst_bit + k + 1) as u32, v);
                    }
                }
                dst_bit += l;
            }
            ArgSpan::Form(f) => {
                let v = eval_form(unit, witness, w_base, &f);
                set_pin(witness, callee_base, (dst_bit + 1) as u32, v);
                dst_bit += 1;
            }
        }
    }
    debug_assert_eq!(dst_bit, callee.input_bits);
    Ok(())
}

#[inline]
fn can_batch4_blake3(
    steps: &[Step],
    chip: &ChipDef,
    defs: &[ChipDef],
    step_idx: usize,
) -> Option<[usize; 4]> {
    if step_idx + 4 > steps.len() {
        return None;
    }
    let mut sites = [0usize; 4];
    for k in 0..4 {
        let Step::Call { site_idx } = steps[step_idx + k] else {
            return None;
        };
        let s = site_idx as usize;
        let site = &chip.calls[s];
        if !defs[site.callee_idx as usize].is_blake3 || site.ret_bits > 0 {
            return None;
        }
        sites[k] = s;
    }
    let first_s = sites[0] as u32;
    for &s in &sites[1..] {
        for sp in &chip.calls[s].arg_spans {
            if let ArgSpan::ChildOut { call_idx, .. } = sp
                && *call_idx >= first_s
            {
                return None;
            }
        }
    }
    Some(sites)
}

fn write_chunk(w: &mut [u64], base: usize, pin: u32, bits: u32, v: u64) {
    let bit = (pin - 1) as usize;
    let word = base + bit / 64;
    let offset = bit % 64;
    let mask = u64::MAX >> (64 - bits);
    w[word] = (w[word] & !(mask << offset)) | ((v & mask) << offset);
    if offset + bits as usize > 64 {
        let n = 64 - offset;
        w[word + 1] = (w[word + 1] & !(mask >> n)) | ((v & mask) >> n);
    }
}

fn read_integer(unit: u64, witness: &[u64], base: usize, bus: &Bus) -> num_bigint::BigUint {
    if let Some(first) = bus.contiguous() {
        let n = bus.len();
        let limbs = (0..n)
            .step_by(32)
            .map(|i| read_chunk(witness, base, first + i as u32, (n - i).min(32) as u32) as u32)
            .collect();
        return num_bigint::BigUint::new(limbs);
    }
    let limbs = (0..bus.len())
        .step_by(32)
        .map(|start| {
            (start..(start + 32).min(bus.len())).fold(0, |word, i| {
                word | (u32::from(eval_form(unit, witness, base, &bus.form(i))) << (i - start))
            })
        })
        .collect();
    num_bigint::BigUint::new(limbs)
}

fn write_integer(witness: &mut [u64], base: usize, pin: u32, width: u32, x: &num_bigint::BigUint) {
    let mut limbs = x.iter_u64_digits();
    for i in (0..width).step_by(64) {
        write_chunk(
            witness,
            base,
            pin + i,
            (width - i).min(64),
            limbs.next().unwrap_or(0),
        );
    }
}

/// Whether `bus` reads none of the `len` pins from `out`. It may then be read a word at a
/// time while those pins are written: none of its bits waits for an earlier one.
#[inline]
fn apart(bus: &Bus, out: u32, len: usize) -> bool {
    bus.pins()
        .is_none_or(|(low, high)| high < out || low as usize >= out as usize + len)
}

/// Writes bits `start..start + len` of `bus`, read in the frame at `src_base`, to the bits
/// from `dst_bit` of the frame at `dst_base`.
#[inline]
fn copy_bus(
    witness: &mut [u64],
    unit: u64,
    bus: &Bus,
    src_base: usize,
    start: usize,
    len: usize,
    dst_base: usize,
    dst_bit: usize,
) {
    let end = start + len;
    let mut at = start;
    while at < end {
        let offset = at % 64;
        let take = (64 - offset).min(end - at);
        let value = bus.word(at / 64, witness, src_base, unit) >> offset;
        let pin = (dst_bit + at - start + 1) as u32;
        write_chunk(witness, dst_base, pin, take as u32, value);
        at += take;
    }
}

/// Writes `bus` to the pins from `out` of the same frame: a word at a time if `words` and
/// none of its bits waits for an earlier one, and otherwise bit by bit in order.
#[inline]
fn write_bus(witness: &mut [u64], unit: u64, base: usize, out: u32, bus: &Bus, words: bool) {
    if words && apart(bus, out, bus.len()) {
        let dst = (out - 1) as usize;
        copy_bus(witness, unit, bus, base, 0, bus.len(), base, dst);
    } else {
        for (i, f) in bus.iter().enumerate() {
            let v = eval_form(unit, witness, base, &f);
            set_pin(witness, base, out + i as u32, v);
        }
    }
}

/// Writes the products `a[i] * b[i]` to the pins from `out`, as [`Step::Products`] has them.
#[inline]
fn write_products(
    witness: &mut [u64],
    unit: u64,
    base: usize,
    out: u32,
    a: &Bus,
    b: &Bus,
    words: bool,
) {
    let n = a.len();
    if words && b.len() >= n && apart(a, out, n) && apart(b, out, n) {
        for (word, at) in (0..n).step_by(64).enumerate() {
            let value = a.word(word, witness, base, unit) & b.word(word, witness, base, unit);
            write_chunk(
                witness,
                base,
                out + at as u32,
                (n - at).min(64) as u32,
                value,
            );
        }
    } else {
        // One product after another, as the steps this one stands for.
        for i in 0..n {
            let val = eval_form(unit, witness, base, &a.form(i))
                && eval_form(unit, witness, base, &b.form(i));
            set_pin(witness, base, out + i as u32, val);
        }
    }
}

/// Writes `(x + y) ^ mask`, as wide as `x`, to the pins from `out`. An empty mask is zero.
#[inline]
fn write_sum(
    witness: &mut [u64],
    unit: u64,
    base: usize,
    out: u32,
    x: &Bus,
    y: &Bus,
    mask: &Bus,
    words: bool,
) {
    let n = x.len();
    let whole = |bus: &Bus| bus.len() >= n && apart(bus, out, n);
    let mut carry = false;
    if words && whole(x) && whole(y) && (mask.is_empty() || whole(mask)) {
        for (word, at) in (0..n).step_by(64).enumerate() {
            let xw = x.word(word, witness, base, unit);
            let yw = y.word(word, witness, base, unit);
            let (sum, c1) = xw.overflowing_add(yw);
            let (sum, c2) = sum.overflowing_add(u64::from(carry));
            carry = c1 | c2;
            let masked = if mask.is_empty() {
                sum
            } else {
                sum ^ mask.word(word, witness, base, unit)
            };
            write_chunk(
                witness,
                base,
                out + at as u32,
                (n - at).min(64) as u32,
                masked,
            );
        }
    } else {
        for i in 0..n {
            let xi = eval_form(unit, witness, base, &x.form(i));
            let yi = eval_form(unit, witness, base, &y.form(i));
            let sum_i = xi ^ yi ^ carry;
            carry = (xi && yi) || ((xi ^ yi) && carry);
            let m_i = if mask.is_empty() {
                false
            } else {
                eval_form(unit, witness, base, &mask.form(i))
            };
            set_pin(witness, base, out + i as u32, sum_i ^ m_i);
        }
    }
}

/// Writes `x - y`, as wide as `x`, to the pins from `out`, and returns whether it borrowed.
#[inline]
fn write_difference(
    witness: &mut [u64],
    unit: u64,
    base: usize,
    out: u32,
    x: &Bus,
    y: &Bus,
    words: bool,
) -> bool {
    let n = x.len();
    let mut borrow = false;
    if words && y.len() >= n && apart(x, out, n) && apart(y, out, n) {
        for (word, at) in (0..n).step_by(64).enumerate() {
            let bits = (n - at).min(64) as u32;
            let keep = u64::MAX >> (64 - bits);
            let xw = x.word(word, witness, base, unit);
            let yw = y.word(word, witness, base, unit) & keep;
            let (diff, b1) = xw.overflowing_sub(yw);
            let (diff, b2) = diff.overflowing_sub(u64::from(borrow));
            // A short last word borrows from the bit above it.
            borrow = if bits == 64 {
                b1 | b2
            } else {
                (diff >> bits) & 1 == 1
            };
            write_chunk(witness, base, out + at as u32, bits, diff);
        }
    } else {
        for i in 0..n {
            let xi = eval_form(unit, witness, base, &x.form(i));
            let yi = eval_form(unit, witness, base, &y.form(i));
            let diff_i = xi ^ yi ^ borrow;
            borrow = (!xi && (yi || borrow)) || (xi && yi && borrow);
            set_pin(witness, base, out + i as u32, diff_i);
        }
    }
    borrow
}

/// The integer on `bus` as limbs, if it fits in `N` of them.
#[inline]
fn read_limbs<const N: usize>(
    unit: u64,
    witness: &[u64],
    base: usize,
    bus: &Bus,
) -> Option<[u64; N]> {
    let words = bus.len().div_ceil(64);
    (words <= N).then(|| {
        std::array::from_fn(|i| {
            if i < words {
                bus.word(i, witness, base, unit)
            } else {
                0
            }
        })
    })
}

/// Writes the low `width` bits of the integer `limbs` from pin `pin`. Past its limbs the
/// integer is zero.
#[inline]
fn write_limbs(witness: &mut [u64], base: usize, pin: u32, width: u32, limbs: &[u64]) {
    for i in (0..width).step_by(64) {
        let limb = limbs.get((i / 64) as usize).copied().unwrap_or(0);
        write_chunk(witness, base, pin + i, (width - i).min(64), limb);
    }
}

#[cfg(test)]
mod tests;
