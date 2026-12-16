//! Decode the IWK1 file from reused buffers, hashing the bytes that are decoded.
//! The step planner joins independent operations within a frame.

use super::{
    AddChunk, AddWord, ArgRun, ArgSpan, BitRun, Bus, CallSite, ChipDef, ChipGroup, CircuitLayout,
    CopyShape, DefHead, FastAffineTable, FlatPorts, Form, Invocations, MuxBits, PortTable, Step,
    index_copy_shapes,
};
use crate::r1cs::stored_matrix::{SideJobs, StoredBody, StoredCsr};
use std::fs;
use std::io::Read;
use std::path::Path;

/// One block of a circuit file being loaded. Its buffer goes back to the thread that
/// reads the file once nothing decodes from it any more.
struct Leaf {
    index: usize,
    bytes: Vec<u8>,
    recycle: std::sync::mpsc::Sender<Vec<u8>>,
}

impl Drop for Leaf {
    fn drop(&mut self) {
        let _ = self.recycle.send(std::mem::take(&mut self.bytes));
    }
}

#[derive(Clone)]
enum Source<'a> {
    Borrowed(&'a [u8]),
    Leaf(std::sync::Arc<Leaf>),
}

/// The bytes `source[start..end]` of the input.
#[derive(Clone)]
struct Piece<'a> {
    source: Source<'a>,
    start: usize,
    end: usize,
}

impl Piece<'_> {
    const EMPTY: Self = Piece {
        source: Source::Borrowed(&[]),
        start: 0,
        end: 0,
    };
}

/// The pieces after the current one. `None` ends the input.
type NextPiece<'a> = Box<dyn FnMut() -> Result<Option<Piece<'a>>, String> + 'a>;

pub(in crate::r1cs) struct Reader<'a> {
    piece: Piece<'a>,
    /// Position in the current piece's source, from `piece.start` to `piece.end`.
    pos: usize,
    next: NextPiece<'a>,
    pub(in crate::r1cs) remaining: usize,
    /// While a span is captured: the pieces it has left behind, and where it began in
    /// the current piece.
    capture: Option<(Vec<Piece<'a>>, usize)>,
}

/// A definition's matrices and steps, or where they are for another thread to decode.
enum BodySource<'a> {
    Decoded(DefBody),
    Bytes {
        matrices: Vec<Piece<'a>>,
        steps: Vec<Piece<'a>>,
        rows: usize,
    },
}

struct DefBody {
    local_a: StoredCsr,
    local_b: StoredCsr,
    local_c: StoredCsr,
    structured: StoredBody,
    steps: Vec<Step>,
}

/// Steps over a chip definition's matrices or steps without decoding them. It walks
/// the layout that `CircuitLayout::read_def_body` decodes, which rejects bytes it does
/// not consume exactly.
struct DefSpan<'r, 'a> {
    r: &'r mut Reader<'a>,
}

impl DefSpan<'_, '_> {
    fn u8(&mut self) -> Result<u8, String> {
        self.r.u8()
    }
    fn u32(&mut self) -> Result<u32, String> {
        self.r.u32()
    }
    fn u32s(&mut self, n: usize) -> Result<(), String> {
        self.r.skip(n.checked_mul(4).ok_or("truncated circuit")?)
    }
    /// A length-prefixed run of `u32`s: a form, a modulus or one bus entry.
    fn vec(&mut self) -> Result<(), String> {
        let n = self.u32()? as usize;
        self.u32s(n)
    }
    fn bus(&mut self) -> Result<(), String> {
        for _ in 0..self.u32()? {
            self.vec()?;
        }
        Ok(())
    }
    /// Offsets and pins of the A, B and C sides.
    fn matrices(&mut self) -> Result<(), String> {
        for _ in 0..6 {
            self.vec()?;
        }
        Ok(())
    }
    fn steps(&mut self) -> Result<(), String> {
        for _ in 0..self.u32()? {
            self.step()?;
        }
        Ok(())
    }
    fn step(&mut self) -> Result<(), String> {
        match self.u8()? {
            0 => {
                self.u32s(2)?;
                self.u8()?;
            }
            1 => {
                self.u32s(1)?;
                self.vec()?;
                self.vec()?;
            }
            2 => {
                self.u32s(1)?;
                self.vec()?;
                self.bus()?;
                self.bus()?;
            }
            3 => {
                self.u32s(1)?;
                self.bus()?;
            }
            4 => {
                self.u32s(1)?;
                self.bus()?;
                self.bus()?;
                self.bus()?;
            }
            5 => {
                self.u32s(1)?;
                self.bus()?;
                self.bus()?;
            }
            8 => {
                self.u32s(1)?;
                self.vec()?;
                self.bus()?;
            }
            9 => self.u32s(1)?,
            10 => {
                self.u32s(3)?;
                self.vec()?;
                self.bus()?;
            }
            11 | 16 => {
                self.u32s(2)?;
                self.vec()?;
                self.bus()?;
                self.bus()?;
            }
            12 => {
                self.u32s(3)?;
                self.vec()?;
                self.bus()?;
                self.bus()?;
            }
            13 => self.u32s(4)?,
            14 => {
                self.u32s(2)?;
                for _ in 0..4 {
                    self.vec()?;
                }
                self.bus()?;
            }
            15 => {
                self.u32s(2)?;
                for _ in 0..3 {
                    self.vec()?;
                }
                self.bus()?;
            }
            tag @ (17 | 20) => {
                self.u32s(3)?;
                self.vec()?;
                if tag == 20 {
                    self.bus()?;
                    self.bus()?;
                }
                for _ in 0..self.u32()? {
                    self.vec()?;
                    self.bus()?;
                }
            }
            18 | 19 => {}
            tag => return Err(format!("unknown Step tag {tag}")),
        }
        Ok(())
    }
}

impl<'a> Reader<'a> {
    #[cfg(test)]
    fn new(bytes: &'a [u8]) -> Self {
        let piece = Piece {
            source: Source::Borrowed(bytes),
            start: 0,
            end: bytes.len(),
        };
        Self::from_parts(piece, Box::new(|| Ok(None)), bytes.len())
    }
    /// The input that `next` hands out, `remaining` bytes in all.
    fn from_stream(next: NextPiece<'a>, remaining: usize) -> Self {
        Self::from_parts(Piece::EMPTY, next, remaining)
    }
    fn from_pieces(pieces: Vec<Piece<'a>>) -> Self {
        let remaining = pieces.iter().map(|p| p.end - p.start).sum();
        let mut pieces = pieces.into_iter();
        Self::from_stream(Box::new(move || Ok(pieces.next())), remaining)
    }
    fn from_parts(piece: Piece<'a>, next: NextPiece<'a>, remaining: usize) -> Self {
        Self {
            pos: piece.start,
            piece,
            next,
            remaining,
            capture: None,
        }
    }
    #[inline]
    fn source(&self) -> &[u8] {
        match &self.piece.source {
            Source::Borrowed(bytes) => bytes,
            Source::Leaf(leaf) => &leaf.bytes,
        }
    }
    /// The unread bytes of the current piece, after moving to the next piece if it is
    /// spent. Empty only at the end of the input.
    fn available(&mut self) -> Result<&[u8], String> {
        while self.pos == self.piece.end {
            let Some(next) = (self.next)()? else { break };
            if let Some((passed, begin)) = &mut self.capture {
                if *begin < self.piece.end {
                    passed.push(Piece {
                        source: self.piece.source.clone(),
                        start: *begin,
                        end: self.piece.end,
                    });
                }
                *begin = next.start;
            }
            self.pos = next.start;
            self.piece = next;
        }
        let end = self.piece.end;
        Ok(&self.source()[self.pos..end])
    }
    #[inline]
    fn read(&mut self, out: &mut [u8]) -> Result<(), String> {
        self.remaining = self
            .remaining
            .checked_sub(out.len())
            .ok_or("truncated circuit")?;
        let end = self.pos + out.len();
        if end <= self.piece.end {
            out.copy_from_slice(&self.source()[self.pos..end]);
            self.pos = end;
            return Ok(());
        }
        self.read_across(out)
    }
    #[cold]
    fn read_across(&mut self, mut out: &mut [u8]) -> Result<(), String> {
        while !out.is_empty() {
            let bytes = self.available()?;
            if bytes.is_empty() {
                return Err("truncated circuit".into());
            }
            let n = bytes.len().min(out.len());
            out[..n].copy_from_slice(&bytes[..n]);
            self.pos += n;
            out = &mut out[n..];
        }
        Ok(())
    }
    fn skip(&mut self, mut n: usize) -> Result<(), String> {
        self.remaining = self.remaining.checked_sub(n).ok_or("truncated circuit")?;
        while n > 0 {
            let available = self.available()?.len();
            if available == 0 {
                return Err("truncated circuit".into());
            }
            let step = available.min(n);
            self.pos += step;
            n -= step;
        }
        Ok(())
    }
    /// Start recording the bytes read from here on.
    fn begin_capture(&mut self) {
        self.capture = Some((Vec::new(), self.pos));
    }
    /// The pieces read since `begin_capture`, sharing their buffers.
    fn end_capture(&mut self) -> Vec<Piece<'a>> {
        let (mut pieces, begin) = self.capture.take().unwrap_or_default();
        if begin < self.pos {
            pieces.push(Piece {
                source: self.piece.source.clone(),
                start: begin,
                end: self.pos,
            });
        }
        pieces
    }
    /// Whether every byte has been read.
    fn at_end(&mut self) -> Result<bool, String> {
        Ok(self.remaining == 0 && self.available()?.is_empty())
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
    pub(in crate::r1cs) fn visit_u32s(
        &mut self,
        n: usize,
        mut emit: impl FnMut(u32),
    ) -> Result<(), String> {
        self.remaining = self
            .remaining
            .checked_sub(n.checked_mul(4).ok_or("truncated circuit")?)
            .ok_or("truncated circuit")?;
        let mut left = n;
        while left > 0 {
            let bytes = self.available()?;
            if bytes.is_empty() {
                return Err("truncated circuit".into());
            }
            let whole = (bytes.len() / 4).min(left);
            if whole == 0 {
                // A value split between two pieces.
                let mut b = [0; 4];
                self.remaining += 4;
                self.read(&mut b)?;
                emit(u32::from_le_bytes(b));
                left -= 1;
                continue;
            }
            for b in bytes[..4 * whole].as_chunks::<4>().0 {
                emit(u32::from_le_bytes(*b));
            }
            self.pos += 4 * whole;
            left -= whole;
        }
        Ok(())
    }
    fn u32_vec(&mut self) -> Result<Vec<u32>, String> {
        let n = self.vector_len()?;
        let mut out = Vec::with_capacity(n);
        self.visit_u32s(n, |v| out.push(v))?;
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
            self.visit_u32s(n, |pin| pins.push(pin))?;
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
        self.visit_u32s(n, |v| pins.push(v))?;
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
                x_contig: x.contiguous(),
                y_contig: y.contiguous(),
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
                let form = |i: usize| {
                    let start = if i == 0 { 0 } else { ends[i - 1] };
                    crate::r1cs::bus::Pins::Many(&pins[start as usize..ends[i] as usize])
                };
                let fast_tables = (0..ends.len())
                    .step_by(192)
                    .map(|start| {
                        let end = (start + 192).min(ends.len());
                        let forms = || (start..end).map(form);
                        FastAffineTable::build(out_pin + start as u32, end - start, forms)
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
    /// Decode and hash the kernel once, compiling its operand programs in the
    /// current Rayon pool. No circuit-dependent work is deferred to first use
    /// of the forward evaluator.
    ///
    /// One helper thread reads the file into 1 MiB buffers while this thread decodes.
    /// With more than two workers, the pool hashes each buffer as a BLAKE3 subtree and
    /// decodes chip matrices and steps straight from the buffers, which return to the
    /// reader once nothing uses them. With one or two, the helper hashes each buffer
    /// and this thread decodes it in place. The digest covers exactly the bytes decoded.
    pub fn load(path: impl AsRef<Path>) -> Result<Self, String> {
        let file = fs::File::open(path).map_err(|e| e.to_string())?;
        let len = usize::try_from(file.metadata().map_err(|e| e.to_string())?.len())
            .map_err(|e| e.to_string())?;
        Self::read_from(file, len, LeafDigest::LEAF)
    }

    /// Decode `len` bytes of `file`, read into buffers of `leaf` bytes. An input of any
    /// other length is rejected.
    fn read_from(mut file: impl Read + Send, len: usize, leaf: usize) -> Result<Self, String> {
        use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
        /// Buffers waiting to be hashed. Past this, this thread hashes the next one.
        const MAX_HASHING: usize = 4;
        // Two workers are both busy decoding and compiling matrices.
        let pool_hashes = rayon::current_num_threads() > 2;
        let digest = LeafDigest::new(len, leaf);
        let digest = &digest;
        let hashing = AtomicUsize::new(0);
        let (full_tx, full_rx) = std::sync::mpsc::sync_channel::<Leaf>(2);
        let (free_tx, free_rx) = std::sync::mpsc::channel::<Vec<u8>>();
        let (decoded, read) = rayon::in_place_scope(|hashes| {
            std::thread::scope(|threads| {
                let reader = threads.spawn(move || -> Result<(), String> {
                    for index in 0.. {
                        let mut bytes = free_rx.try_recv().unwrap_or_default();
                        bytes.resize(leaf, 0);
                        let mut filled = 0;
                        while filled < bytes.len() {
                            match file.read(&mut bytes[filled..]) {
                                Ok(0) => break,
                                Ok(n) => filled += n,
                                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
                                Err(e) => return Err(e.to_string()),
                            }
                        }
                        if filled == 0 {
                            break;
                        }
                        bytes.truncate(filled);
                        if !pool_hashes {
                            digest.hash_leaf(index, &bytes);
                        }
                        let recycle = free_tx.clone();
                        // The decoder stops taking buffers once it fails or has the input.
                        if full_tx
                            .send(Leaf {
                                index,
                                bytes,
                                recycle,
                            })
                            .is_err()
                        {
                            break;
                        }
                    }
                    Ok(())
                });
                let hashing = &hashing;
                let next = move || -> Result<Option<Piece<'_>>, String> {
                    let Ok(leaf) = full_rx.recv() else {
                        return Ok(None);
                    };
                    let leaf = std::sync::Arc::new(leaf);
                    if pool_hashes {
                        if hashing.load(Relaxed) < MAX_HASHING {
                            hashing.fetch_add(1, Relaxed);
                            let leaf = std::sync::Arc::clone(&leaf);
                            hashes.spawn(move |_| {
                                digest.hash_leaf(leaf.index, &leaf.bytes);
                                hashing.fetch_sub(1, Relaxed);
                            });
                        } else {
                            digest.hash_leaf(leaf.index, &leaf.bytes);
                        }
                    }
                    let end = leaf.bytes.len();
                    Ok(Some(Piece {
                        source: Source::Leaf(leaf),
                        start: 0,
                        end,
                    }))
                };
                let decoded = CircuitLayout::decode(Reader::from_stream(Box::new(next), len));
                let read = reader
                    .join()
                    .map_err(|_| "circuit reader panicked".to_string())
                    .and_then(|read| read);
                (decoded, read)
            })
        });
        // A read error explains a decoder that ran out of input.
        read?;
        Ok(Self {
            layout: decoded?,
            digest: digest.finish()?,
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

    /// Everything in a chip definition but its matrices and steps. Without `jobs`,
    /// those are returned as the pieces of input they occupy, along with the matrices'
    /// row count, for another thread to decode; with `jobs`, they are decoded here.
    fn read_def_head<'a>(
        r: &mut Reader<'a>,
        jobs: Option<&SideJobs<'_, '_>>,
    ) -> Result<(DefHead, BodySource<'a>), String> {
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
        let decoded = match jobs {
            Some(jobs) => {
                let local_a = jobs.read(r, rows)?;
                let local_b = jobs.read(r, rows)?;
                let local_c = jobs.read(r, rows)?;
                Some((local_a, local_b, local_c))
            }
            None => {
                r.begin_capture();
                DefSpan { r: &mut *r }.matrices()?;
                None
            }
        };
        let matrices = r.end_capture();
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
        let body = match decoded {
            Some((local_a, local_b, local_c)) => {
                let structured = StoredBody::new(&local_a, &local_b, &local_c);
                BodySource::Decoded(DefBody {
                    local_a,
                    local_b,
                    local_c,
                    structured,
                    steps: r.def_steps()?,
                })
            }
            None => {
                r.begin_capture();
                DefSpan { r: &mut *r }.steps()?;
                BodySource::Bytes {
                    matrices,
                    steps: r.end_capture(),
                    rows,
                }
            }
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

    /// Decode a definition's matrices and steps from exactly the bytes its head found.
    /// Each part is self-delimiting, so decoding it to the last byte reads what a
    /// sequential decoder would have.
    fn read_def_body(
        matrices: Vec<Piece<'_>>,
        steps: Vec<Piece<'_>>,
        rows: usize,
        jobs: &SideJobs<'_, '_>,
    ) -> Result<DefBody, String> {
        let mut r = Reader::from_pieces(matrices);
        let local_a = jobs.read(&mut r, rows)?;
        let local_b = jobs.read(&mut r, rows)?;
        let local_c = jobs.read(&mut r, rows)?;
        if !r.at_end()? {
            return Err("chip matrices have trailing bytes".into());
        }
        let structured = StoredBody::new(&local_a, &local_b, &local_c);
        let mut r = Reader::from_pieces(steps);
        let steps = r.def_steps()?;
        if !r.at_end()? {
            return Err("chip steps have trailing bytes".into());
        }
        Ok(DefBody {
            local_a,
            local_b,
            local_c,
            structured,
            steps,
        })
    }

    fn read(mut r: Reader<'_>, jobs: &SideJobs<'_, '_>) -> Result<Self, String> {
        let public_words = r.u32()? as usize;
        let word_log = r.u32()?;
        let packet_log = r.u32()?;
        let port_log = r.u32()?;
        let whole_ports = r.u32()? as usize;
        let run_ports = r.u32()? as usize;
        let scalar_copy_eq = r.u32()? as usize;

        // Matrices and steps hold nearly all of the circuit's bytes. With more than two
        // workers, this thread decodes only the rest of each definition and the pool
        // decodes those parts, while this thread goes on to place and wire the frames.
        let num_defs = r.u32()? as usize;
        if num_defs > r.remaining {
            return Err("truncated circuit".into());
        }
        let bodies: Vec<std::sync::OnceLock<Result<DefBody, String>>> =
            (0..num_defs).map(|_| Default::default()).collect();
        // Bytes of definitions waiting for a worker. Each keeps the buffers it was read
        // into, so past this bound this thread decodes the next one itself.
        const MAX_QUEUED: usize = 32 << 20;
        let queued = std::sync::atomic::AtomicUsize::new(0);
        let (heads, group_of_chip, groups, nodes, ports, extra_copy_shapes) =
            rayon::in_place_scope(|scope| {
                let mut heads = Vec::with_capacity(num_defs);
                let inline = (rayon::current_num_threads() <= 2).then_some(jobs);
                for slot in &bodies {
                    let (head, body) = Self::read_def_head(&mut r, inline)?;
                    match body {
                        BodySource::Decoded(body) => {
                            let _ = slot.set(Ok(body));
                        }
                        BodySource::Bytes {
                            matrices,
                            steps,
                            rows,
                        } => {
                            use std::sync::atomic::Ordering::Relaxed;
                            let len: usize =
                                matrices.iter().chain(&steps).map(|p| p.end - p.start).sum();
                            let decode = move || {
                                let _ = slot.set(Self::read_def_body(matrices, steps, rows, jobs));
                            };
                            if queued.load(Relaxed) + len > MAX_QUEUED {
                                decode();
                            } else {
                                queued.fetch_add(len, Relaxed);
                                let queued = &queued;
                                scope.spawn(move |_| {
                                    decode();
                                    queued.fetch_sub(len, Relaxed);
                                });
                            }
                        }
                    }
                    heads.push(head);
                }
                Self::read_tail(&mut r, heads, whole_ports)
            })?;
        let defs = heads
            .into_iter()
            .zip(bodies)
            .map(|(head, body)| {
                let body = body
                    .into_inner()
                    .unwrap_or(Err("chip definition not decoded".into()))?;
                let mut def = ChipDef {
                    name: head.name,
                    is_blake3: head.is_blake3,
                    is_blake3_xof: head.is_blake3_xof,
                    blake2: None,
                    used_words: head.used_words,
                    word_stride_log: head.word_stride_log,
                    packet_log: head.packet_log,
                    input_bits: head.input_bits,
                    local_bits: head.local_bits,
                    priv_slots: head.priv_slots,
                    priv_slot_bits: head.priv_slot_bits,
                    output_start_pin: head.output_start_pin,
                    output_pins: head.output_pins,
                    local_a: body.local_a,
                    local_b: body.local_b,
                    local_c: body.local_c,
                    structured: body.structured,
                    output: head.output,
                    calls: head.calls,
                    steps: body.steps,
                };
                def.blake2 = crate::r1cs::blake2::Blake2Chip::recognize(&def);
                Ok(def)
            })
            .collect::<Result<Vec<_>, String>>()?;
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
/// BLAKE3 of a `len`-byte input, hashed as one subtree per leaf in any order.
struct LeafDigest {
    len: usize,
    /// A power of two of BLAKE3 chunks, so that every leaf but the last is a whole subtree.
    leaf: usize,
    cvs: Vec<std::sync::OnceLock<[u8; 32]>>,
}

impl LeafDigest {
    /// The leaf that the loader reads at a time.
    const LEAF: usize = 1 << 20;

    fn new(len: usize, leaf: usize) -> Self {
        assert!(leaf.is_power_of_two() && leaf >= 1024);
        Self {
            len,
            leaf,
            cvs: (0..len.div_ceil(leaf))
                .map(|_| Default::default())
                .collect(),
        }
    }

    /// Hash the leaf at `index`. A lone leaf is the whole input, hashed as the root.
    fn hash_leaf(&self, index: usize, bytes: &[u8]) {
        use blake3::hazmat::HasherExt;
        let Some(slot) = self.cvs.get(index) else {
            return;
        };
        let cv = if self.cvs.len() == 1 {
            *blake3::hash(bytes).as_bytes()
        } else {
            blake3::Hasher::new()
                .set_input_offset((index * self.leaf) as u64)
                .update(bytes)
                .finalize_non_root()
        };
        let _ = slot.set(cv);
    }

    /// Merge the leaves along BLAKE3's tree.
    fn finish(&self) -> Result<[u8; 32], String> {
        use blake3::hazmat::{Mode, left_subtree_len, merge_subtrees_root};
        match self.cvs.len() {
            0 => return Ok(*blake3::hash(&[]).as_bytes()),
            1 => return self.cv(0),
            _ => {}
        }
        let left = left_subtree_len(self.len as u64) as usize;
        let root = merge_subtrees_root(
            &self.subtree(0, left)?,
            &self.subtree(left, self.len - left)?,
            Mode::Hash,
        );
        Ok(*root.as_bytes())
    }

    fn cv(&self, index: usize) -> Result<[u8; 32], String> {
        self.cvs[index]
            .get()
            .copied()
            .ok_or("circuit not fully hashed".into())
    }

    fn subtree(&self, start: usize, len: usize) -> Result<[u8; 32], String> {
        use blake3::hazmat::{Mode, left_subtree_len, merge_subtrees_non_root};
        if len <= self.leaf {
            return self.cv(start / self.leaf);
        }
        let left = left_subtree_len(len as u64) as usize;
        Ok(merge_subtrees_non_root(
            &self.subtree(start, left)?,
            &self.subtree(start + left, len - left)?,
            Mode::Hash,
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

    #[test]
    fn leaf_digest_is_blake3() {
        for leaf in [1024, LeafDigest::LEAF] {
            let bytes = sample_bytes(9 * leaf + 3);
            for len in [
                0,
                1,
                1024,
                leaf - 1,
                leaf,
                leaf + 1,
                2 * leaf,
                3 * leaf + 5,
                4 * leaf,
                5 * leaf - 1,
                8 * leaf,
                9 * leaf + 3,
            ] {
                let input = &bytes[..len];
                let digest = LeafDigest::new(len, leaf);
                // In reverse, as the pool may finish them.
                for (i, block) in input.chunks(leaf).enumerate().rev() {
                    digest.hash_leaf(i, block);
                }
                assert_eq!(
                    digest.finish().unwrap(),
                    *blake3::hash(input).as_bytes(),
                    "leaf {leaf} len {len}"
                );
            }
            // A leaf that was never hashed is an error, not a digest of something else.
            let digest = LeafDigest::new(2 * leaf, leaf);
            digest.hash_leaf(0, &bytes[..leaf]);
            assert!(digest.finish().is_err());
        }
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
        let whole = load(BATCH, BATCH.len(), LeafDigest::LEAF, 1).unwrap();
        assert_eq!(whole.digest(), blake3::hash(BATCH).as_bytes());
        let expected = format!("{:?}", whole.layout());
        for leaf in [1024, 4096, LeafDigest::LEAF] {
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
        for leaf in [1024, LeafDigest::LEAF] {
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

    /// The reader fills buffers ahead of the decoder. When the decoder stops with input
    /// left over, the reader must stop too.
    #[test]
    fn stopping_early_releases_the_reader() {
        const LEAF: usize = LeafDigest::LEAF;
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
    fn reader_crosses_and_captures_pieces() {
        let bytes = sample_bytes(4000);
        let pieces = |cuts: &[usize]| {
            let mut ends = cuts.to_vec();
            ends.push(bytes.len());
            let mut start = 0;
            ends.into_iter()
                .map(|end| {
                    let p = Piece {
                        source: Source::Borrowed(&bytes),
                        start,
                        end,
                    };
                    start = end;
                    p
                })
                .collect::<Vec<_>>()
        };
        // After a u32 and 6 skipped bytes: 400 captured values, 597 more, 2 bytes left.
        let tail: Vec<u32> = (10..3998)
            .step_by(4)
            .map(|i| u32::from_le_bytes(bytes[i..i + 4].try_into().unwrap()))
            .collect();
        let first = u32::from_le_bytes(bytes[..4].try_into().unwrap());
        for cuts in [
            vec![],
            vec![1, 2, 3],
            vec![5, 6, 7, 1001, 1003, 2047],
            vec![4, 8, 3999],
        ] {
            let mut r = Reader::from_pieces(pieces(&cuts));
            assert_eq!(r.u32().unwrap(), first);
            r.skip(6).unwrap();
            r.begin_capture();
            let mut got = Vec::new();
            r.visit_u32s(400, |v| got.push(v)).unwrap();
            let mut captured = Reader::from_pieces(r.end_capture());
            let mut again = Vec::new();
            captured.visit_u32s(400, |v| again.push(v)).unwrap();
            assert!(captured.at_end().unwrap());
            let mut rest = Vec::new();
            r.visit_u32s(597, |v| rest.push(v)).unwrap();
            r.skip(2).unwrap();
            assert!(r.at_end().unwrap());
            assert_eq!(got, tail[..400]);
            assert_eq!(again, tail[..400]);
            assert_eq!(rest, tail[400..]);
        }
    }

    #[test]
    fn integers_and_length_mismatch() {
        let bytes: Vec<u8> = [0x12345678u32, 42, 91]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect();
        let mut r = Reader::new(&bytes);
        let mut values = Vec::new();
        r.visit_u32s(3, |v| values.push(v)).unwrap();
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
        assert!(Reader::new(&[0; 7]).visit_u32s(2, |_| ()).is_err());
        assert!(
            Reader::new(&[0; 8])
                .visit_u32s(usize::MAX / 2, |_| ())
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
