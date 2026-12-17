//! Witness generation and constraint evaluation for 64 invocations of one frame at a time.
//!
//! A frame's bit-level steps cost one operation per pin they read. Run for 64 invocations
//! at once, with each pin held as a word whose bit `b` belongs to invocation `b`, the same
//! steps cost one word operation per pin for all 64. The frames' words are transposed in at
//! the start and out at the end. Hints that are integers (a quotient, a remainder, a folded
//! residue) are computed per invocation, as the ordinary path computes them.
//!
//! Standalone arithmetic frames and independent late step ranges use the same
//! bit-sliced evaluator. The scalar walk supplies inputs and consumes outputs.

use super::circuit::{AddWord, Bus, ChipDef, Step};
use super::limbs::{div_rem, limbs};
use crate::phase_buffer::PhaseBuffer;
use num_bigint::BigUint;

/// Invocations run together.
pub const BATCH: usize = 64;

/// Exchanges rows and columns of a 64 by 64 bit matrix: bit `j` of row `i` becomes bit `i`
/// of row `j`.
fn transpose(a: &mut [u64; 64]) {
    let mut j = 32;
    let mut m: u64 = 0x0000_0000_FFFF_FFFF;
    while j != 0 {
        let mut k = 0;
        while k < 64 {
            let t = ((a[k] >> j) ^ a[k + j]) & m;
            a[k] ^= t << j;
            a[k + j] ^= t;
            k = (k + j + 1) & !j;
        }
        j >>= 1;
        m ^= m << j;
    }
}

/// Whether this module runs `step`.
fn runs(step: &Step) -> bool {
    matches!(
        step,
        Step::Product { .. }
            | Step::MuxBits { .. }
            | Step::ProductRun { .. }
            | Step::Products { .. }
            | Step::WordAdd { .. }
            | Step::PackedAdd { .. }
            | Step::AddMasked { .. }
            | Step::DivRemConst { .. }
            | Step::ProductDivRem { .. }
            | Step::LinearDivRem { .. }
            | Step::MersenneFold { .. }
            | Step::LateBegin
            | Step::LateEnd
    ) || matches!(step, Step::Mux { x, y, .. } if x.len() == y.len())
}

/// Whether every step of `chip` is one this module runs.
pub fn eligible(chip: &ChipDef) -> bool {
    chip.calls.is_empty()
        && chip.priv_slots == 0
        && !chip.steps.is_empty()
        && chip.steps.iter().all(runs)
}

#[inline]
fn form(vals: &[u64], form: &[u32]) -> u64 {
    form.iter().fold(0, |acc, &pin| acc ^ vals[pin as usize])
}

/// The integer each invocation holds on `rows`, one row per bit, as 64-bit limbs.
fn integers(rows: &[u64]) -> Vec<Vec<u64>> {
    let limbs = rows.len().div_ceil(64);
    let mut out = vec![vec![0u64; limbs]; BATCH];
    for limb in 0..limbs {
        let mut block = [0u64; 64];
        let slice = &rows[64 * limb..rows.len().min(64 * limb + 64)];
        block[..slice.len()].copy_from_slice(slice);
        transpose(&mut block);
        for (lane, value) in out.iter_mut().enumerate() {
            value[limb] = block[lane];
        }
    }
    out
}

/// Pack the requested low bits of each lane into one word per pin.
/// The last source word may also contain bits outside the requested range.
fn pack_pins(pins: &mut [u64], lanes: usize, word: impl Fn(usize, usize) -> u64) {
    assert!(lanes <= BATCH);
    for (i, dst) in pins.chunks_mut(64).enumerate() {
        let mut block = [0u64; 64];
        for (lane, slot) in block[..lanes].iter_mut().enumerate() {
            *slot = word(lane, i);
        }
        transpose(&mut block);
        dst.copy_from_slice(&block[..dst.len()]);
    }
}

/// Writes each invocation's integer, `width` bits of it, from pin `pin`.
fn write_integers(vals: &mut [u64], pin: u32, width: u32, values: &[Vec<u64>]) {
    let dst = &mut vals[pin as usize..][..width as usize];
    pack_pins(dst, values.len(), |lane, i| {
        values[lane].get(i).copied().unwrap_or(0)
    });
}

fn big(limbs: &[u64]) -> BigUint {
    BigUint::from_bytes_le(
        &limbs
            .iter()
            .flat_map(|limb| limb.to_le_bytes())
            .collect::<Vec<_>>(),
    )
}

fn bus_rows(vals: &[u64], bus: &Bus) -> Vec<u64> {
    bus.iter().map(|f| form(vals, &f)).collect()
}

/// Bit `i` of a [`AddWord`] operand: its covering pin span, then the constant mask.
fn word_operand_bit(vals: &[u64], operand: &AddWord, i: usize) -> u64 {
    let mut bit = 0;
    for part in operand.parts {
        let (shift, bits) = (usize::from(part.shift), usize::from(part.bits));
        if part.pin != 0 && (shift..shift + bits).contains(&i) {
            bit ^= vals[part.pin as usize + i - shift];
        }
    }
    if (operand.unit >> i) & 1 == 1 {
        bit ^= vals[0];
    }
    bit
}

/// The frames of one batch, filled.
pub struct Filled {
    /// Each frame's `used_words` words, one frame after another.
    pub words: PhaseBuffer<u64>,
    /// Each frame's output, as 64-bit limbs.
    pub outputs: Vec<Vec<u64>>,
}

/// Pin zero holds the unit. The following pins hold the requested prefix of each frame.
fn load(
    chip: &ChipDef,
    witness: &[u64],
    bases: &[usize],
    unit: bool,
    pins: usize,
) -> PhaseBuffer<u64> {
    let mut vals = PhaseBuffer::filled(64 * chip.used_words + 1, 0);
    vals[0] = if unit { u64::MAX } else { 0 };
    pack_pins(&mut vals[1..][..pins], bases.len(), |lane, i| {
        witness[bases[lane] + i]
    });
    vals
}

/// Each slot's `used_words` words, one slot after another.
fn store(chip: &ChipDef, vals: &[u64], lanes: usize) -> PhaseBuffer<u64> {
    let words = chip.used_words;
    let mut filled = PhaseBuffer::filled(lanes * words, 0);
    for word in 0..words {
        let mut block = [0u64; 64];
        block.copy_from_slice(&vals[1 + 64 * word..65 + 64 * word]);
        transpose(&mut block);
        for lane in 0..lanes {
            filled[lane * words + word] = block[lane];
        }
    }
    filled
}

/// The late step ranges of `chip`, each from after its `LateBegin` to its `LateEnd`, if it
/// has any and this module runs every step in them.
pub fn late_ranges(chip: &ChipDef) -> Option<Vec<(usize, usize)>> {
    let mut ranges = Vec::new();
    let mut begin = None;
    for (at, step) in chip.steps.iter().enumerate() {
        match (step, begin) {
            (Step::LateBegin, _) => begin = Some(at + 1),
            (Step::LateEnd, Some(first)) => {
                ranges.push((first, at));
                begin = None;
            }
            (step, Some(_)) if !runs(step) => return None,
            _ => {}
        }
    }
    (!ranges.is_empty()).then_some(ranges)
}

/// Runs the late step `ranges` of `chip`, in order, for the slots at the words `bases`,
/// whose other steps the walk has run. Returns each slot's words.
pub fn fill_late(
    chip: &ChipDef,
    ranges: &[(usize, usize)],
    witness: &[u64],
    bases: &[usize],
    unit: bool,
) -> PhaseBuffer<u64> {
    let mut vals = load(chip, witness, bases, unit, 64 * chip.used_words);
    for &(first, end) in ranges {
        run(&chip.steps[first..end], &mut vals, bases.len());
    }
    store(chip, &vals, bases.len())
}

/// Fills the frames of `chip` whose slots start at the words `bases`, at most [`BATCH`] of
/// them, from the inputs already in `witness`. It only reads `witness`; the caller writes
/// the result back.
pub fn fill(chip: &ChipDef, witness: &[u64], bases: &[usize], unit: bool) -> Filled {
    // Read only inputs so the output written ahead cannot influence the recomputation.
    let mut vals = load(chip, witness, bases, unit, chip.input_bits);
    run(&chip.steps, &mut vals, bases.len());
    let mut outputs = integers(&bus_rows(&vals, &chip.output));
    outputs.truncate(bases.len());
    Filled {
        words: store(chip, &vals, bases.len()),
        outputs,
    }
}

/// Runs `steps`, all of which [`runs`] accepts, on `lanes` slots at once.
fn run(steps: &[Step], vals: &mut [u64], lanes: usize) {
    for step in steps {
        match step {
            Step::Product { out_pin, a, b } => {
                vals[*out_pin as usize] = form(vals, a) & form(vals, b);
            }
            Step::MuxBits { out_pin, bits } => {
                bits.run(
                    vals,
                    |v, p| v[p as usize],
                    |v, i, x| v[(*out_pin + i) as usize] = x,
                );
            }
            Step::Mux {
                out_pin, dir, x, y, ..
            } => {
                let d = form(vals, dir);
                for i in 0..x.len() {
                    let value = (form(vals, &y.form(i)) & d) | (form(vals, &x.form(i)) & !d);
                    vals[*out_pin as usize + i] = value;
                }
            }
            Step::ProductRun {
                out_pin,
                x_pin,
                bit_pin,
                bits,
            } => {
                let bit = vals[*bit_pin as usize];
                for i in 0..*bits as usize {
                    let x = if *x_pin == 0 {
                        0
                    } else {
                        vals[*x_pin as usize + i]
                    };
                    vals[*out_pin as usize + i] = x & bit;
                }
            }
            Step::Products { out_pin, a, b } => {
                for i in 0..a.len() {
                    vals[*out_pin as usize + i] = form(&vals, &a.form(i)) & form(&vals, &b.form(i));
                }
            }
            Step::WordAdd {
                out_pin,
                bits,
                x,
                y,
            } => {
                let mut carry = 0u64;
                for i in 0..*bits as usize {
                    let (xi, yi) = (word_operand_bit(vals, x, i), word_operand_bit(vals, y, i));
                    vals[*out_pin as usize + i] = xi ^ yi ^ carry;
                    carry = (xi & yi) | ((xi ^ yi) & carry);
                }
            }
            Step::PackedAdd { out_pin, chunks } => {
                let mut carry = 0u64;
                let mut pin = *out_pin as usize;
                for c in chunks {
                    for i in 0..c.bits as usize {
                        let side = |start: u32, mask: u64| {
                            let value = if start == 0 {
                                0
                            } else {
                                vals[start as usize + i]
                            };
                            value ^ if (mask >> i) & 1 == 1 { vals[0] } else { 0 }
                        };
                        let (x, y) = (side(c.x_pin, c.x_mask), side(c.y_pin, c.y_mask));
                        let sum = x ^ y ^ carry;
                        carry = (x & y) | ((x ^ y) & carry);
                        vals[pin + i] = sum;
                    }
                    pin += c.bits as usize;
                }
            }
            Step::AddMasked {
                out_pin,
                x,
                y,
                mask,
            } => {
                let mut carry = 0u64;
                for i in 0..x.len() {
                    let (xi, yi) = (form(vals, &x.form(i)), form(vals, &y.form(i)));
                    let mi = if mask.is_empty() {
                        0
                    } else {
                        form(vals, &mask.form(i))
                    };
                    vals[*out_pin as usize + i] = xi ^ yi ^ carry ^ mi;
                    carry = (xi & yi) | ((xi ^ yi) & carry);
                }
            }
            Step::DivRemConst {
                quot_pin,
                rem_pin,
                width,
                modulus,
                x,
            } => {
                let numerators = integers(&bus_rows(vals, x));
                let (mut quotients, mut remainders) = (Vec::new(), Vec::new());
                // Numerators of up to 512 bits by a modulus of up to 256, as a field
                // product's are, divide in limbs.
                let narrow = limbs::<4>(modulus).filter(|_| x.len() <= 512);
                for n in &numerators[..lanes] {
                    if let Some(d) = &narrow {
                        let mut wide = [0u64; 8];
                        wide[..n.len()].copy_from_slice(n);
                        let (q, r) = div_rem(&wide, d);
                        quotients.push(q.to_vec());
                        remainders.push(r.to_vec());
                        continue;
                    }
                    let n = big(n);
                    let q = &n / modulus;
                    remainders.push((n - &q * modulus).to_u64_digits());
                    quotients.push(q.to_u64_digits());
                }
                write_integers(vals, *quot_pin, *width, &quotients);
                if *rem_pin != 0 {
                    write_integers(vals, *rem_pin, *width, &remainders);
                }
            }
            Step::ProductDivRem {
                quot_pin,
                rem_pin,
                width,
                modulus,
                x,
                y,
            } => {
                let xs = integers(&bus_rows(vals, x));
                let ys = integers(&bus_rows(vals, y));
                let (mut quotients, mut remainders) = (Vec::new(), Vec::new());
                for (x, y) in xs.iter().zip(&ys).take(lanes) {
                    let product = big(x) * big(y);
                    let q = &product / modulus;
                    remainders.push((product - &q * modulus).to_u64_digits());
                    quotients.push(q.to_u64_digits());
                }
                write_integers(vals, *quot_pin, *width, &quotients);
                write_integers(vals, *rem_pin, *width, &remainders);
            }
            Step::LinearDivRem {
                quot_pin,
                rem_pin,
                width,
                modulus,
                coeffs,
                xs,
                product,
            } => {
                let operands: Vec<_> = xs.iter().map(|x| integers(&bus_rows(vals, x))).collect();
                let factors = product
                    .as_ref()
                    .map(|(a, b)| (integers(&bus_rows(vals, a)), integers(&bus_rows(vals, b))));
                let (mut quotients, mut remainders) = (Vec::new(), Vec::new());
                for lane in 0..lanes {
                    let mut sum: BigUint = coeffs
                        .iter()
                        .zip(&operands)
                        .map(|(c, x)| c * big(&x[lane]))
                        .sum();
                    if let Some((a, b)) = &factors {
                        sum += big(&a[lane]) * big(&b[lane]);
                    }
                    let q = &sum / modulus;
                    remainders.push((sum - &q * modulus).to_u64_digits());
                    quotients.push(q.to_u64_digits());
                }
                write_integers(vals, *quot_pin, *width, &quotients);
                write_integers(vals, *rem_pin, modulus.bits() as u32, &remainders);
            }
            Step::MersenneFold {
                out_pin,
                in_pin,
                in_bits,
                k,
            } => {
                let (start, bits, k) = (*in_pin as usize, *in_bits as usize, *k as usize);
                let inputs = integers(&vals[start..start + bits]);
                let mask = (1u64 << k) - 1;
                let folded: Vec<Vec<u64>> = inputs[..lanes]
                    .iter()
                    .map(|limbs| {
                        let mut sum = 0u64;
                        let mut at = 0;
                        while at < bits {
                            let len = k.min(bits - at);
                            let (word, offset) = (at / 64, at % 64);
                            let mut chunk = limbs[word] >> offset;
                            if offset + len > 64 {
                                chunk |= limbs[word + 1] << (64 - offset);
                            }
                            sum += chunk & (u64::MAX >> (64 - len));
                            sum = (sum & mask) + (sum >> k);
                            at += k;
                        }
                        vec![sum & mask]
                    })
                    .collect();
                write_integers(vals, *out_pin, k as u32, &folded);
            }
            Step::LateBegin | Step::LateEnd => {}
            _ => unreachable!("checked by `runs`"),
        }
    }
}

/// Evaluate matrix operands for consecutive frame instances in packed or dense storage.
pub fn eval_abc(
    chip: &ChipDef,
    witness: &[u64],
    first_base: usize,
    stride: usize,
    unit: u64,
    a: &mut [u64],
    b: &mut [u64],
    c: &mut [u64],
) {
    let packets = chip.packets();
    let lanes = a.len() / packets;
    let words = chip.used_words;
    let mut vals = vec![0u64; 64 * words + 1];
    vals[0] = 0u64.wrapping_sub(unit & 1);
    pack_pins(&mut vals[1..], lanes, |lane, i| {
        witness[first_base + lane * stride + i]
    });
    for (csr, out) in [(&chip.local_a, a), (&chip.local_b, b), (&chip.local_c, c)] {
        for packet in 0..packets {
            let row = 64 * packet;
            if csr.offsets[row] == csr.offsets[row + 64] {
                continue;
            }
            let mut block = [0u64; 64];
            for (lane, value) in block.iter_mut().enumerate() {
                *value = csr
                    .pins(row + lane)
                    .iter()
                    .fold(0, |acc, &pin| acc ^ vals[pin as usize]);
            }
            transpose(&mut block);
            for lane in 0..lanes {
                out[lane * packets + packet] = block[lane];
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn packing_stops_at_the_last_input_pin() {
        for n in [0usize, 1, 63, 64, 65, 127, 128] {
            let mut pins = [0; 128];
            pack_pins(&mut pins[..n], 3, |lane, i| {
                assert!(i < n.div_ceil(64));
                [u64::MAX, 0, u64::MAX][lane]
            });
            assert!(pins[..n].iter().all(|&p| p == 0b101));
            assert!(pins[n..].iter().all(|&p| p == 0));
        }
    }

    #[test]
    fn transpose_exchanges_rows_and_columns() {
        let mut a = [0u64; 64];
        let mut state = 0x9e37_79b9_7f4a_7c15_u64;
        for row in &mut a {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            *row = state ^ (state >> 31);
        }
        let original = a;
        transpose(&mut a);
        for (i, row) in original.iter().enumerate() {
            for (j, column) in a.iter().enumerate() {
                assert_eq!((column >> i) & 1, (row >> j) & 1);
            }
        }
    }
}
