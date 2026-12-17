//! Stream the reference IWK1 file, hashing the bytes that are decoded.
//! The step planner joins independent operations within a frame.

mod packed;

use super::{
    AddChunk, AddWord, ArgRun, ArgSpan, BitRun, Bus, CallSite, ChipDef, ChipGroup, CircuitLayout,
    CopyShape, DefHead, FastAffineTable, FlatPorts, Form, Invocations, MuxBits, PortTable, Step,
    index_copy_shapes,
};
use crate::r1cs::stored_matrix::{SideJobs, StoredCsr};
use std::fs;
use std::io::{BufRead, BufReader, Read};
use std::path::Path;

/// Hash the exact stream consumed by the IWK1 decoder.
struct HashingReader<R> {
    input: R,
    hash: blake3::Hasher,
}

impl<R: Read> Read for HashingReader<R> {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        let n = self.input.read(buf)?;
        self.hash.update(&buf[..n]);
        Ok(n)
    }
}

pub(in crate::r1cs) struct Reader<'a> {
    input: Box<dyn BufRead + 'a>,
    pub(in crate::r1cs) remaining: usize,
}

struct DefBody {
    local_a: StoredCsr,
    local_b: StoredCsr,
    local_c: StoredCsr,
    steps: Vec<Step>,
}

impl DefHead {
    fn finish(self, body: DefBody) -> ChipDef {
        let mut def = ChipDef {
            name: self.name,
            is_blake3: self.is_blake3,
            is_blake3_xof: self.is_blake3_xof,
            blake2: None,
            used_words: self.used_words,
            word_stride_log: self.word_stride_log,
            packet_log: self.packet_log,
            input_bits: self.input_bits,
            local_bits: self.local_bits,
            priv_slots: self.priv_slots,
            priv_slot_bits: self.priv_slot_bits,
            output_start_pin: self.output_start_pin,
            output_pins: self.output_pins,
            local_a: body.local_a,
            local_b: body.local_b,
            local_c: body.local_c,
            output: self.output,
            calls: self.calls,
            steps: body.steps,
        };
        def.blake2 = crate::r1cs::blake2::Blake2Chip::recognize(&def);
        def
    }
}

impl<'a> Reader<'a> {
    #[cfg(test)]
    fn new(bytes: &'a [u8]) -> Self {
        Self {
            input: Box::new(bytes),
            remaining: bytes.len(),
        }
    }

    fn read(&mut self, out: &mut [u8]) -> Result<(), String> {
        self.remaining = self
            .remaining
            .checked_sub(out.len())
            .ok_or("truncated circuit")?;
        self.input.read_exact(out).map_err(|e| e.to_string())
    }

    fn at_end(&mut self) -> Result<bool, String> {
        Ok(self.remaining == 0 && self.input.fill_buf().map_err(|e| e.to_string())?.is_empty())
    }

    fn array<const N: usize>(&mut self) -> Result<[u8; N], String> {
        let mut b = [0; N];
        self.read(&mut b)?;
        Ok(b)
    }
    fn u8(&mut self) -> Result<u8, String> {
        Ok(self.array::<1>()?[0])
    }
    pub(in crate::r1cs) fn u32(&mut self) -> Result<u32, String> {
        Ok(u32::from_le_bytes(self.array()?))
    }
    fn u64(&mut self) -> Result<u64, String> {
        Ok(u64::from_le_bytes(self.array()?))
    }
    fn string(&mut self) -> Result<String, String> {
        let n = self.u32()? as usize;
        if n > self.remaining {
            return Err("truncated circuit string".into());
        }
        let mut b = vec![0; n];
        self.read(&mut b)?;
        String::from_utf8(b).map_err(|e| e.to_string())
    }
    pub(in crate::r1cs) fn vector_len(&mut self) -> Result<usize, String> {
        let n = self.u32()? as usize;
        if n > self.remaining / 4 {
            return Err("truncated circuit vector".into());
        }
        Ok(n)
    }
    pub(in crate::r1cs) fn extend_u32s(
        &mut self,
        mut n: usize,
        dest: &mut impl Extend<u32>,
    ) -> Result<(), String> {
        if n > self.remaining / 4 {
            return Err("truncated circuit".into());
        }
        while n > 0 {
            let (words, _) = self
                .input
                .fill_buf()
                .map_err(|e| e.to_string())?
                .as_chunks::<4>();
            let whole = words.len().min(n);
            if whole == 0 {
                // A value split between two buffers.
                dest.extend([self.u32()?]);
                n -= 1;
            } else {
                dest.extend(words[..whole].iter().copied().map(u32::from_le_bytes));
                self.input.consume(4 * whole);
                self.remaining -= 4 * whole;
                n -= whole;
            }
        }
        Ok(())
    }
    fn u32_vec(&mut self) -> Result<Vec<u32>, String> {
        let n = self.vector_len()?;
        let mut out = Vec::with_capacity(n);
        self.extend_u32s(n, &mut out)?;
        Ok(out)
    }

    fn nonzero_modulus(&mut self) -> Result<num_bigint::BigUint, String> {
        let value = num_bigint::BigUint::new(self.u32_vec()?);
        if value.bits() == 0 {
            return Err("zero modulus in arithmetic witness step".into());
        }
        Ok(value)
    }

    fn bus(&mut self) -> Result<Bus, String> {
        let (ends, pins) = self.forms()?;
        Ok(Bus::from_parts(ends, pins))
    }

    /// The forms of a bus as they are stored: where each ends in the pins, and the pins.
    fn forms(&mut self) -> Result<(Vec<u32>, Vec<u32>), String> {
        let len = self.vector_len()?;
        self.forms_of_len(len)
    }

    fn forms_of_len(&mut self, len: usize) -> Result<(Vec<u32>, Vec<u32>), String> {
        let mut ends = Vec::with_capacity(len);
        let mut pins = Vec::new();
        for _ in 0..len {
            let n = self.u32()? as usize;
            if n > self.remaining / 4 {
                return Err("truncated bus pins".into());
            }
            self.extend_u32s(n, &mut pins)?;
            ends.push(u32::try_from(pins.len()).map_err(|_| "bus exceeds 32-bit pin offsets")?);
        }
        Ok((ends, pins))
    }

    fn arg_span(&mut self) -> Result<ArgSpan, String> {
        match self.u8()? {
            0 => Ok(ArgSpan::Zero { len: self.u32()? }),
            1 => Ok(ArgSpan::One { len: self.u32()? }),
            2 => Ok(ArgSpan::Pins {
                start_pin: self.u32()?,
                len: self.u32()?,
            }),
            3 => Ok(ArgSpan::Priv {
                slot: self.u32()?,
                start_bit: self.u32()?,
                len: self.u32()?,
            }),
            4 => Ok(ArgSpan::ChildOut {
                call_idx: self.u32()?,
                start_bit: self.u32()?,
                len: self.u32()?,
            }),
            5 => Ok(ArgSpan::Form(self.u32_vec()?)),
            tag => Err(format!("unknown ArgSpan tag {tag}")),
        }
    }

    // Decode short carry operands inline. Most selects have one output bit
    // and go straight into a run without constructing either input bus.
    fn short_form(&mut self) -> Result<smallvec::SmallVec<[u32; 4]>, String> {
        let n = self.vector_len()?;
        let mut pins = smallvec::SmallVec::with_capacity(n);
        self.extend_u32s(n, &mut pins)?;
        Ok(pins)
    }

    fn mux(&mut self, steps: &mut Vec<Step>) -> Result<(), String> {
        let out_pin = self.u32()?;
        let dir = self.short_form()?;
        let width = self.vector_len()?;
        if width == 1 {
            let x = self.short_form()?;
            if self.vector_len()? != 1 {
                return Err("mismatched mux widths".into());
            }
            let y = self.short_form()?;
            if let Some(Step::MuxBits {
                out_pin: first,
                bits,
            }) = steps.last_mut()
                && first.checked_add(bits.count) == Some(out_pin)
            {
                bits.push(&dir, &x, &y);
            } else {
                let mut bits = MuxBits::default();
                bits.push(&dir, &x, &y);
                steps.push(Step::MuxBits { out_pin, bits });
            }
        } else {
            let (ends, pins) = self.forms_of_len(width)?;
            let x = Bus::from_parts(ends, pins);
            let y = self.bus()?;
            if x.len() != y.len() {
                return Err("mismatched mux widths".into());
            }
            steps.push(Step::Mux {
                out_pin,
                dir: dir.into_vec(),
                x,
                y,
            });
        }
        Ok(())
    }

    fn steps(&mut self, count: usize) -> Result<Vec<Step>, String> {
        // Schoolbook multiplication expands into many one-bit products in the
        // artifact. Fuse them as they arrive so the interpreter never allocates
        // storage for that unbatched program.
        let mut steps = Vec::with_capacity(count.min(256));
        for _ in 0..count {
            let tag = self.u8()?;
            if tag == 2 {
                self.mux(&mut steps)?;
                continue;
            }
            let step = self.step(tag)?;
            if !extend_product_run(steps.last_mut(), &step) {
                steps.push(step);
            }
        }
        let mut steps = join_products(steps);
        for step in &mut steps {
            if let Step::MuxBits { bits, .. } = step {
                bits.data.shrink_to_fit();
            }
        }
        steps.shrink_to_fit();
        Ok(steps)
    }
    /// A definition's counted steps, with its late sections balanced.
    fn def_steps(&mut self) -> Result<Vec<Step>, String> {
        let num_steps = self.u32()? as usize;
        let steps = self.steps(num_steps)?;
        let mut open = false;
        for step in &steps {
            let begin = matches!(step, Step::LateBegin);
            if (begin && open) || (matches!(step, Step::LateEnd) && !open) {
                return Err("unbalanced late steps".into());
            }
            open = (open || begin) && !matches!(step, Step::LateEnd);
        }
        if open {
            return Err("unbalanced late steps".into());
        }
        Ok(steps)
    }
    fn step(&mut self, tag: u8) -> Result<Step, String> {
        match tag {
            0 => {
                let out_pin = self.u32()?;
                let bits = self.u32()?;
                let tag = self.u8()?;
                if tag != 0 {
                    return Err(format!("unsupported IWK1 private input tag {tag}"));
                }
                Ok(Step::Priv { out_pin, bits })
            }
            1 => Ok(Step::Product {
                out_pin: self.u32()?,
                a: self.u32_vec()?,
                b: self.u32_vec()?,
            }),
            3 => {
                let out_pin = self.u32()?;
                // The lookup tables are built from the stored forms. A bus that they replace
                // is never read, so it is not made.
                let (ends, pins) = self.forms()?;
                let fast_tables = ends
                    .chunks(192)
                    .enumerate()
                    .map(|(i, block)| {
                        let start = i * 192;
                        let first = if start == 0 { 0 } else { ends[start - 1] };
                        FastAffineTable::build(out_pin + start as u32, first, block, &pins)
                    })
                    .collect::<Option<Vec<_>>>()
                    .unwrap_or_default();
                if fast_tables.is_empty() {
                    let vals = Bus::from_parts(ends, pins);
                    Ok(Step::Affine { out_pin, vals })
                } else {
                    Ok(Step::AffineLookup(fast_tables))
                }
            }
            4 => {
                let out_pin = self.u32()?;
                let x = self.bus()?;
                let y = self.bus()?;
                let mask = self.bus()?;
                if mask.is_empty()
                    && x.len() == y.len()
                    && let (Some(a), Some(b)) =
                        (AddWord::plan(&x, out_pin), AddWord::plan(&y, out_pin))
                {
                    return Ok(Step::WordAdd {
                        out_pin,
                        bits: x.len() as u32,
                        x: a,
                        y: b,
                    });
                }
                if mask.is_empty()
                    && let Some(chunks) = AddChunk::plan(&x, &y, out_pin)
                {
                    return Ok(Step::PackedAdd { out_pin, chunks });
                }
                Ok(Step::AddMasked {
                    out_pin,
                    x,
                    y,
                    mask,
                })
            }
            5 => Ok(Step::SubExact {
                out_pin: self.u32()?,
                x: self.bus()?,
                y: self.bus()?,
            }),
            8 => Ok(Step::WriteIf {
                dst_pin: self.u32()?,
                guard: self.u32_vec()?,
                vals: self.bus()?,
            }),
            10 => Ok(Step::DivRemConst {
                quot_pin: self.u32()?,
                rem_pin: self.u32()?,
                width: self.u32()?,
                modulus: self.nonzero_modulus()?,
                x: self.bus()?,
            }),
            12 => Ok(Step::ProductDivRem {
                quot_pin: self.u32()?,
                rem_pin: self.u32()?,
                width: self.u32()?,
                modulus: self.nonzero_modulus()?,
                x: self.bus()?,
                y: self.bus()?,
            }),
            18 => Ok(Step::LateBegin),
            19 => Ok(Step::LateEnd),
            tag @ (17 | 20) => {
                let (quot_pin, rem_pin, width) = (self.u32()?, self.u32()?, self.u32()?);
                let modulus = self.nonzero_modulus()?;
                let product = if tag == 20 {
                    Some((self.bus()?, self.bus()?))
                } else {
                    None
                };
                let terms = self.u32()? as usize;
                let (mut coeffs, mut xs) = (Vec::new(), Vec::new());
                for _ in 0..terms {
                    coeffs.push(num_bigint::BigUint::new(self.u32_vec()?));
                    xs.push(self.bus()?);
                }
                if quot_pin == 0 || rem_pin == 0 || (terms == 0 && product.is_none()) {
                    return Err("invalid linear quotient hint".into());
                }
                Ok(Step::LinearDivRem {
                    quot_pin,
                    rem_pin,
                    width,
                    modulus,
                    coeffs,
                    xs,
                    product,
                })
            }
            13 => {
                let (out_pin, in_pin, in_bits, k) =
                    (self.u32()?, self.u32()?, self.u32()?, self.u32()?);
                if !(1..=63).contains(&k) || in_pin == 0 || out_pin == 0 {
                    return Err("invalid Mersenne fold hint".into());
                }
                Ok(Step::MersenneFold {
                    out_pin,
                    in_pin,
                    in_bits,
                    k,
                })
            }
            11 => Ok(Step::FieldQuotient {
                out_pin: self.u32()?,
                width: self.u32()?,
                modulus: self.nonzero_modulus()?,
                x: self.bus()?,
                y: self.bus()?,
            }),
            14 => Ok(Step::BabaiSplit {
                out_pin: self.u32()?,
                half_digits: self.u32()?,
                modulus: self.nonzero_modulus()?,
                basis: [
                    self.nonzero_modulus()?,
                    self.nonzero_modulus()?,
                    self.nonzero_modulus()?,
                ],
                k: self.bus()?,
            }),
            15 => {
                let (out_pin, digits) = (self.u32()?, self.u32()?);
                let modulus = self.nonzero_modulus()?;
                let basis = [self.nonzero_modulus()?, self.nonzero_modulus()?];
                let [a, b] = &basis;
                if a * a + a * b + b * b != modulus {
                    return Err("scalar split basis does not have the modulus as its norm".into());
                }
                Ok(Step::ScalarSplit {
                    out_pin,
                    digits,
                    basis,
                    k: self.bus()?,
                })
            }
            16 => {
                let (out_pin, width) = (self.u32()?, self.u32()?);
                let modulus = self.nonzero_modulus()?;
                let (k, p) = (self.bus()?, self.bus()?);
                if p.len() != 2 * width as usize {
                    return Err("point hint needs two coordinates".into());
                }
                Ok(Step::PointMul {
                    out_pin,
                    width,
                    modulus,
                    k,
                    p,
                })
            }
            9 => Ok(Step::Call {
                site_idx: self.u32()?,
            }),
            tag => Err(format!("unknown Step tag {tag}")),
        }
    }
}

/// Schoolbook leaves AND a contiguous operand slice with one multiplier bit.
/// All source pins must precede the run, so one word operation preserves
/// sequential step semantics even when another frame uses a different layout.
fn extend_product_run(previous: Option<&mut Step>, next: &Step) -> bool {
    fn pins(step: &Step) -> Option<(u32, u32, u32)> {
        if let Step::Product { out_pin, a, b } = step
            && let ([x], [bit]) = (a.as_slice(), b.as_slice())
            && *x != 0
            && *bit != 0
        {
            return Some((*out_pin, *x, *bit));
        }
        None
    }
    let (Some(last), Some((dst, x, bit))) = (previous, pins(next)) else {
        return false;
    };
    let (out_pin, x_pin, bit_pin, bits) = match *last {
        Step::ProductRun {
            out_pin,
            x_pin,
            bit_pin,
            bits,
        } => (out_pin, x_pin, bit_pin, bits),
        _ => {
            let Some((d, a, b)) = pins(last) else {
                return false;
            };
            (d, a, b, 1)
        }
    };
    if bits == 64
        || bit_pin != bit
        || bit_pin >= out_pin
        || x >= out_pin
        || x_pin.checked_add(bits) != Some(x)
        || out_pin.checked_add(bits) != Some(dst)
    {
        return false;
    }
    *last = Step::ProductRun {
        out_pin,
        x_pin,
        bit_pin,
        bits: bits + 1,
    };
    true
}

/// The fewest consecutive products worth joining into one [`Step::Products`].
const MIN_PRODUCTS: usize = 4;

/// Joins each run of consecutive products with consecutive output pins, none of which reads
/// a pin from the run's first output on, into one [`Step::Products`]. No product of such a
/// run sees another's output, so they may be evaluated together.
fn join_products(steps: Vec<Step>) -> Vec<Step> {
    fn flush(run: &mut Vec<(Form, Form)>, first: u32, out: &mut Vec<Step>) {
        if run.len() < MIN_PRODUCTS {
            let products = run.drain(..).zip(first..);
            out.extend(products.map(|((a, b), out_pin)| Step::Product { out_pin, a, b }));
        } else {
            let (a, b): (Vec<Form>, Vec<Form>) = run.drain(..).unzip();
            out.push(Step::Products {
                out_pin: first,
                a: a.into(),
                b: b.into(),
            });
        }
    }
    let mut out = Vec::with_capacity(steps.len());
    let mut run: Vec<(Form, Form)> = Vec::new();
    let mut first = 0;
    for step in steps {
        let Step::Product { out_pin, a, b } = step else {
            flush(&mut run, first, &mut out);
            out.push(step);
            continue;
        };
        let next = first.checked_add(run.len() as u32);
        let before = |pin: u32| a.iter().chain(&b).all(|&p| p < pin);
        if run.is_empty() || next != Some(out_pin) || !before(first) {
            flush(&mut run, first, &mut out);
            first = out_pin;
        }
        if before(first) {
            run.push((a, b));
        } else {
            // It reads its own output pin or a later one: leave it as it is.
            out.push(Step::Product { out_pin, a, b });
        }
    }
    flush(&mut run, first, &mut out);
    out
}

/// Verifier-selected standalone program with its artifact-bound transcript identity.
pub struct KernelCircuit {
    layout: CircuitLayout,
    digest: [u8; 32],
}

impl KernelCircuit {
    /// Stream the reference IWK1 export and compile matrix sides in the
    /// selected Rayon pool. For deployment use [Self::load_recovery].
    pub fn load(path: impl AsRef<Path>) -> Result<Self, String> {
        let file = fs::File::open(path).map_err(|e| e.to_string())?;
        let len = usize::try_from(file.metadata().map_err(|e| e.to_string())?.len())
            .map_err(|e| e.to_string())?;
        Self::read_from(file, len, 1 << 20)
    }

    /// Decode `len` bytes of `file`, read into buffers of `leaf` bytes. An input of any
    /// other length is rejected.
    fn read_from(file: impl Read, len: usize, leaf: usize) -> Result<Self, String> {
        let mut source = HashingReader {
            input: file,
            hash: blake3::Hasher::new(),
        };
        let layout = CircuitLayout::decode(Reader {
            input: Box::new(BufReader::with_capacity(leaf, &mut source)),
            remaining: len,
        })?;
        Ok(Self {
            layout,
            digest: *source.hash.finalize().as_bytes(),
        })
    }

    pub(crate) fn into_layout(self) -> CircuitLayout {
        self.layout
    }

    pub fn layout(&self) -> &CircuitLayout {
        &self.layout
    }
    pub fn digest(&self) -> &[u8; 32] {
        &self.digest
    }
}

impl CircuitLayout {
    pub fn load_kernel(path: impl AsRef<Path>) -> Result<Self, String> {
        Ok(KernelCircuit::load(path)?.layout)
    }

    /// The layout of the IWK1 circuit that `r` reads.
    fn decode(mut r: Reader<'_>) -> Result<Self, String> {
        if &r.array::<4>()? != b"IWK1" {
            return Err("expected standalone IWK1 circuit".into());
        }
        let pending = std::sync::atomic::AtomicUsize::new(0);
        rayon::in_place_scope(|scope| {
            Self::read(
                r,
                &SideJobs {
                    scope,
                    pending: &pending,
                },
            )
        })
    }

    fn read_def(r: &mut Reader<'_>, jobs: &SideJobs<'_, '_>) -> Result<(DefHead, DefBody), String> {
        let name = r.string()?;
        let is_blake3 = name == "blake3Compress";
        let is_blake3_xof = name == "blake3CompressXof";
        let used_words = r.u32()? as usize;
        let word_stride_log = r.u32()?;
        let packet_log = r.u32()?;
        let input_bits = r.u32()? as usize;
        let local_bits = r.u32()? as usize;
        let priv_slots = r.u32()? as usize;
        let rows = 64usize
            .checked_shl(packet_log)
            .filter(|&n| n != 0)
            .ok_or("packet domain too large")?;
        let local_a = jobs.read(r, rows)?;
        let local_b = jobs.read(r, rows)?;
        let local_c = jobs.read(r, rows)?;
        let output = r.bus()?;
        let output_start_pin = output.contiguous();
        let output_pins = output.leading_pins();

        let num_calls = r.u32()? as usize;
        let mut calls = Vec::with_capacity(num_calls);
        let mut priv_slot_bits = vec![0usize; priv_slots];
        for _ in 0..num_calls {
            let callee_idx = r.u32()?;
            let ret_pin = r.u32()?;
            let ret_bits = r.u32()?;
            let num_spans = r.u32()? as usize;
            let mut arg_spans = Vec::with_capacity(num_spans);
            for _ in 0..num_spans {
                let sp = r.arg_span()?;
                if let ArgSpan::Priv {
                    slot,
                    start_bit,
                    len,
                } = sp
                {
                    let s = slot as usize;
                    priv_slot_bits[s] = priv_slot_bits[s].max((start_bit + len) as usize);
                }
                arg_spans.push(sp);
            }
            let expected = r.bus()?;
            calls.push(CallSite {
                callee_idx,
                ret_pin,
                ret_bits,
                arg_runs: ArgRun::plan(&arg_spans),
                arg_spans,
                expected,
            });
        }
        let body = DefBody {
            local_a,
            local_b,
            local_c,
            steps: r.def_steps()?,
        };
        let head = DefHead {
            name,
            is_blake3,
            is_blake3_xof,
            used_words,
            word_stride_log,
            packet_log,
            input_bits,
            local_bits,
            priv_slots,
            priv_slot_bits,
            output_start_pin,
            output_pins,
            output,
            calls,
        };
        Ok((head, body))
    }

    fn read(mut r: Reader<'_>, jobs: &SideJobs<'_, '_>) -> Result<Self, String> {
        let public_words = r.u32()? as usize;
        let word_log = r.u32()?;
        let packet_log = r.u32()?;
        let port_log = r.u32()?;
        let whole_ports = r.u32()? as usize;
        let run_ports = r.u32()? as usize;
        let scalar_copy_eq = r.u32()? as usize;

        let num_defs = r.u32()? as usize;
        if num_defs > r.remaining {
            return Err("truncated circuit".into());
        }
        let mut heads = Vec::with_capacity(num_defs);
        let mut bodies = Vec::with_capacity(num_defs);
        for _ in 0..num_defs {
            let (head, body) = Self::read_def(&mut r, jobs)?;
            heads.push(head);
            bodies.push(body);
        }
        let (heads, group_of_chip, groups, nodes, ports, extra_copy_shapes) =
            Self::read_tail(&mut r, heads, whole_ports)?;
        let defs = heads
            .into_iter()
            .zip(bodies)
            .map(|(head, body)| head.finish(body))
            .collect();
        Ok(Self {
            extra_copy_shapes,
            public_words,
            word_log,
            packet_log,
            port_log,
            whole_ports,
            run_ports,
            scalar_copy_eq,
            defs,
            group_of_chip,
            groups,
            nodes,
            ports,
        })
    }

    /// The frame placement, call graph and copy ports that follow the definitions.
    #[allow(clippy::type_complexity)]
    fn read_tail(
        r: &mut Reader<'_>,
        heads: Vec<DefHead>,
        whole_ports: usize,
    ) -> Result<
        (
            Vec<DefHead>,
            Vec<Option<usize>>,
            Vec<ChipGroup>,
            Invocations,
            PortTable,
            Vec<[u8; 3]>,
        ),
        String,
    > {
        let group_map_len = r.u32()? as usize;
        let mut group_of_chip = Vec::with_capacity(group_map_len);
        for _ in 0..group_map_len {
            let v = r.u32()?;
            group_of_chip.push(if v == u32::MAX {
                None
            } else {
                Some(v as usize)
            });
        }

        let num_groups = r.u32()? as usize;
        let mut groups = Vec::with_capacity(num_groups);
        for _ in 0..num_groups {
            groups.push(ChipGroup {
                chip_idx: r.u32()? as usize,
                invocations: r.u32()? as usize,
                word_base: r.u32()? as usize,
                packet_base: r.u32()? as usize,
            });
        }

        let nodes = Invocations::read(r)?;

        let num_ports = r.u32()? as usize;
        let shape = CopyShape {
            defs: &heads,
            nodes: &nodes,
            groups: &groups,
            group_of_chip: &group_of_chip,
            whole_ports,
        };
        let mut generated = crate::r1cs::copy_walk::compile(&shape, num_ports);
        let mut flat = FlatPorts::default();
        let mut words = Vec::new();
        let mut runs = Vec::new();
        let mut batch = 0;
        for i in 0..num_ports {
            words.clear();
            runs.clear();
            let mask = r.u64()?;
            let n = r.u32()?;
            for _ in 0..n {
                words.push(r.u32()?);
            }
            let n = r.u32()?;
            for _ in 0..n {
                let word = r.u32()?;
                let [src_bit, dst_lane, len, _] = r.array()?;
                if u16::from(src_bit) + u16::from(len) > 64
                    || u16::from(dst_lane) + u16::from(len) > 64
                {
                    return Err("copy run exceeds word or packet".into());
                }
                runs.push(BitRun {
                    word,
                    src_bit,
                    dst_lane,
                    len,
                    shared_shape: None,
                });
            }
            if let Some(expected) = &generated {
                let port = expected
                    .walk
                    .as_ref()
                    .unwrap()
                    .port(i, &mut batch, &expected.patterns);
                let tuple = |r: BitRun| (r.word, r.src_bit, r.dst_lane, r.len);
                if port.const_mask == mask
                    && port.words().eq(words.iter().copied())
                    && port
                        .runs
                        .iter()
                        .map(tuple)
                        .eq(runs.iter().copied().map(tuple))
                {
                    continue;
                }
                // All previous entries matched the wire exactly. Reconstruct that
                // prefix only for kernels that supply their own copy equations.
                for prior in expected.range(0..i) {
                    flat.push(prior.const_mask, prior.words, prior.runs.iter())?;
                }
                generated = None;
            }
            flat.push(mask, &words, runs.iter().copied())?;
        }
        if !r.at_end()? {
            return Err("trailing circuit bytes".into());
        }

        let mut ports = generated.unwrap_or_else(|| flat.finish());
        let extra_copy_shapes = index_copy_shapes(&mut ports);
        if let Some(walk) = &mut ports.walk {
            walk.build_columns(&ports.patterns);
        }
        Ok((
            heads,
            group_of_chip,
            groups,
            nodes,
            ports,
            extra_copy_shapes,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_bytes(len: usize) -> Vec<u8> {
        let mut x = 0x9e37_79b9_7f4a_7c15u64;
        (0..len)
            .map(|_| {
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                x as u8
            })
            .collect()
    }

    const BATCH: &[u8] = include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/batch.iwk"
    ));

    /// Loads `len` bytes of `bytes` in `leaf`-byte buffers on a pool of `workers`. A
    /// load that never returns fails the test instead of hanging it.
    fn load(
        bytes: &[u8],
        len: usize,
        leaf: usize,
        workers: usize,
    ) -> Result<KernelCircuit, String> {
        let bytes = bytes.to_vec();
        let (done, result) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let pool = rayon::ThreadPoolBuilder::new()
                .num_threads(workers)
                .build()
                .unwrap();
            let _ = done.send(pool.install(|| KernelCircuit::read_from(&bytes[..], len, leaf)));
        });
        result
            .recv_timeout(std::time::Duration::from_secs(120))
            .expect("the loader stopped")
    }

    /// Small buffers put the fixture's definitions across many of them, as the Recovery
    /// circuit's are across 1 MiB ones.
    #[test]
    fn buffered_load_is_the_same_at_every_buffer_size_and_worker_count() {
        let whole = load(BATCH, BATCH.len(), 1 << 20, 1).unwrap();
        assert_eq!(whole.digest(), blake3::hash(BATCH).as_bytes());
        let expected = format!("{:?}", whole.layout());
        for leaf in [1024, 4096, 1 << 20] {
            for workers in [1, 2, 3, 8] {
                let kernel = load(BATCH, BATCH.len(), leaf, workers).unwrap();
                assert_eq!(kernel.digest(), whole.digest(), "{leaf} {workers}");
                assert_eq!(
                    format!("{:?}", kernel.layout()),
                    expected,
                    "{leaf} {workers}"
                );
            }
        }
    }

    #[test]
    fn reject_input_of_another_length_or_content() {
        let n = BATCH.len();
        let mut longer = BATCH.to_vec();
        longer.push(0);
        let mut altered = BATCH.to_vec();
        altered[0] ^= 1;
        for leaf in [1024, 1 << 20] {
            for workers in [1, 2, 8] {
                let rejected = |bytes: &[u8], len: usize, case: &str| {
                    assert!(
                        load(bytes, len, leaf, workers).is_err(),
                        "{case} {leaf} {workers}"
                    );
                };
                rejected(&[], 0, "empty");
                rejected(&altered, n, "not IWK1");
                rejected(&BATCH[..n - 1], n - 1, "one byte short");
                rejected(&BATCH[..n / 2], n / 2, "half");
                rejected(&longer, n + 1, "a trailing byte");
                rejected(&longer, n, "a byte past the declared length");
                // The file changed length after its size was taken.
                rejected(BATCH, n - 1, "longer than declared");
                rejected(BATCH, n + 1, "shorter than declared");
                rejected(&BATCH[..n / 2], n, "half of what was declared");
            }
        }
    }

    #[test]
    fn reading_stays_in_the_selected_pool() {
        struct Input<'a> {
            pool: &'a rayon::ThreadPool,
            bytes: &'a [u8],
        }
        impl Read for Input<'_> {
            fn read(&mut self, out: &mut [u8]) -> std::io::Result<usize> {
                assert!(self.pool.current_thread_index().is_some());
                self.bytes.read(out)
            }
        }

        for workers in 1..=10 {
            let pool = crate::composition::build_qos_pool(workers);
            let input = Input {
                pool: &pool,
                bytes: BATCH,
            };
            let kernel = pool
                .install(|| KernelCircuit::read_from(input, BATCH.len(), 1024))
                .unwrap();
            assert_eq!(kernel.digest(), blake3::hash(BATCH).as_bytes());
        }
    }

    #[test]
    fn reject_early_and_trailing_data() {
        const LEAF: usize = 1 << 20;
        let mut not_a_circuit = vec![0; 8 * LEAF];
        not_a_circuit[..4].copy_from_slice(b"IWC2");
        let mut trailing = BATCH.to_vec();
        trailing.resize(8 * LEAF, 0);
        for workers in [1, 2, 8] {
            for leaf in [1024, LEAF] {
                assert!(load(&not_a_circuit, 8 * LEAF, leaf, workers).is_err());
                assert!(load(&trailing, 8 * LEAF, leaf, workers).is_err());
            }
        }
    }

    #[test]
    fn reader_crosses_buffers() {
        let bytes = sample_bytes(4000);
        let tail: Vec<u32> = (10..3998)
            .step_by(4)
            .map(|i| u32::from_le_bytes(bytes[i..i + 4].try_into().unwrap()))
            .collect();
        for size in [1, 2, 3, 4, 5, 7, 1001, 2047, 3999] {
            let mut r = Reader {
                input: Box::new(BufReader::with_capacity(size, &bytes[..])),
                remaining: bytes.len(),
            };
            assert_eq!(r.array::<10>().unwrap(), bytes[..10]);
            let mut got = Vec::new();
            r.extend_u32s(400, &mut got).unwrap();
            r.extend_u32s(597, &mut got).unwrap();
            assert_eq!(r.array::<2>().unwrap(), bytes[3998..]);
            assert!(r.at_end().unwrap());
            assert_eq!(got, tail);
        }
    }

    #[test]
    fn affine_blocks_use_absolute_offsets_and_respect_dependencies() {
        // Start after a preceding block. Unit pins have their own output mask.
        let mut pins = vec![1, 2, 3, 0];
        pins.extend(65..=576);
        let table = FastAffineTable::build(600, 3, &[515, 516], &pins).unwrap();
        assert_eq!((table.min_word, table.max_word), (1, 8));
        assert_eq!(table.unit_mask, [1, 0, 0]);
        assert_eq!(table.bit_masks[0], [1, 0, 0]);
        assert_eq!(table.bit_masks[511], [2, 0, 0]);
        pins[515] = 600;
        assert!(FastAffineTable::build(600, 3, &[515, 516], &pins).is_none());
        pins[3..].fill(0);
        assert!(FastAffineTable::build(600, 3, &[515, 516], &pins).is_none());
    }

    #[test]
    fn integers_and_length_mismatch() {
        let bytes: Vec<u8> = [0x12345678u32, 42, 91]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect();
        let mut r = Reader::new(&bytes);
        let mut values = Vec::new();
        r.extend_u32s(3, &mut values).unwrap();
        assert_eq!(values, [0x12345678, 42, 91]);
        assert!(r.at_end().unwrap());
        assert!(r.u8().is_err());

        let word = |bytes: &[u8]| {
            let mut r = Reader::new(bytes);
            r.u32()?;
            if !r.at_end()? {
                return Err("extra".to_string());
            }
            Ok(())
        };
        assert!(word(&[0; 3]).is_err());
        assert!(word(&[0; 5]).is_err());
        assert!(word(&[0; 4]).is_ok());
        let mut values = Vec::new();
        assert!(Reader::new(&[0; 7]).extend_u32s(2, &mut values).is_err());
        assert!(
            Reader::new(&[0; 8])
                .extend_u32s(usize::MAX / 2, &mut values)
                .is_err()
        );
    }

    #[test]
    fn mux_decode_keeps_carry_order_and_checks_both_widths() {
        let mut bytes = Vec::new();
        for out in [12, 13, 19] {
            bytes.push(2);
            // A selector larger than the inline capacity, then two one-bit buses.
            bytes.extend(
                [out, 5u32, 1, 2, 3, 4, 5, 1, 1, 6, 1, 1, 7]
                    .into_iter()
                    .flat_map(u32::to_le_bytes),
            );
        }
        let read = |bytes: &[u8]| Reader::new(bytes).steps(3);
        let steps = read(&bytes).unwrap();
        assert!(matches!(&steps[..],
            [Step::MuxBits {out_pin:12,bits:a}, Step::MuxBits {out_pin:19,bits:b}]
                if a.count == 2 && b.count == 1));
        let end = bytes.len();
        bytes[end - 12..end - 8].copy_from_slice(&0u32.to_le_bytes());
        assert!(read(&bytes).is_err());
    }

    /// Joining products must not change what a frame computes. The programs here mix long
    /// independent runs with products that read the one before, their own output or a later
    /// pin, and with gaps in the output pins.
    #[test]
    fn joined_products_compute_what_the_single_products_did() {
        let mut state = 0x5EED_0FA7_E57A_11CEu64;
        let mut next = |n: usize| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state >> 11) as usize % n
        };
        // Runs the program on `frame`, pin by pin: bit `p` is pin `p`, and pin zero is one.
        let run = |steps: &[Step], frame: &mut Vec<bool>, together: bool| {
            let form = |frame: &[bool], form: &[u32]| {
                form.iter().fold(false, |x, &p| x ^ frame[p as usize])
            };
            for step in steps {
                match step {
                    Step::Product { out_pin, a, b } => {
                        frame[*out_pin as usize] = form(frame, a) & form(frame, b);
                    }
                    Step::Products { out_pin, a, b } if together => {
                        // All of a batch at once, as the witness writer reads them by words.
                        let values: Vec<bool> = (0..a.len())
                            .map(|i| form(frame, &a.form(i)) & form(frame, &b.form(i)))
                            .collect();
                        let out = *out_pin as usize;
                        frame[out..out + values.len()].copy_from_slice(&values);
                    }
                    Step::Products { out_pin, a, b } => {
                        for i in 0..a.len() {
                            frame[*out_pin as usize + i] =
                                form(frame, &a.form(i)) & form(frame, &b.form(i));
                        }
                    }
                    _ => unreachable!(),
                }
            }
        };
        let mut joined_steps = 0;
        for _ in 0..300 {
            let inputs = 40;
            let mut steps = Vec::new();
            let mut out = inputs as u32 + 1;
            for _ in 0..60 + next(200) {
                if next(12) == 0 {
                    out += 1 + next(3) as u32; // a gap, as another step's outputs leave
                }
                let mut operand = |own: u32| -> Form {
                    (0..next(4))
                        .map(|_| match next(40) {
                            0 => own,                                                // its own output
                            1 => own + 1 + next(5) as u32, // a pin not yet written
                            2..=5 => own - 1 - next(3.min(own as usize - 1)) as u32, // a recent one
                            _ => next(inputs + 1) as u32,  // an input, or the unit
                        })
                        .collect()
                };
                let (a, b) = (operand(out), operand(out));
                steps.push(Step::Product { out_pin: out, a, b });
                out += 1;
            }
            let pins = out as usize + 8;
            let joined = join_products(steps.clone());
            joined_steps += joined
                .iter()
                .filter(|step| matches!(step, Step::Products { .. }))
                .count();
            let outputs = |steps: &[Step]| -> usize {
                steps
                    .iter()
                    .map(|step| match step {
                        Step::Products { a, .. } => a.len(),
                        _ => 1,
                    })
                    .sum()
            };
            assert_eq!(outputs(&joined), steps.len());
            for _ in 0..4 {
                let mut frame: Vec<bool> = (0..pins).map(|_| next(2) == 1).collect();
                frame[0] = true;
                let (mut single, mut in_order, mut together) =
                    (frame.clone(), frame.clone(), frame);
                run(&steps, &mut single, false);
                run(&joined, &mut in_order, false);
                run(&joined, &mut together, true);
                assert_eq!(single, in_order);
                assert_eq!(single, together);
            }
        }
        assert!(joined_steps > 300, "only {joined_steps} batches");
    }
}
