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

use super::circuit::{Bus, ChipDef, Step};
use super::limbs::{self, Digits};
use crate::field::linear::transpose_64x64 as transpose;
use crate::phase_buffer::PhaseBuffer;
use std::ops::Range;

/// Invocations run together.
pub const BATCH: usize = 64;

/// Whether this module runs `step`.
fn runs(step: &Step) -> bool {
    matches!(
        step,
        Step::MuxBits { .. }
            | Step::Products { .. }
            | Step::PackedAdd { .. }
            | Step::AddMasked { .. }
            | Step::DivRem(_)
            | Step::MersenneFold { .. }
            | Step::LateBegin
            | Step::LateEnd
    ) || matches!(step, Step::Mux { x, y, .. } if x.len() == y.len())
}

/// Whether every step of `chip` is one this module runs.
pub fn eligible(chip: &ChipDef) -> bool {
    chip.program.calls.is_empty()
        && chip.program.priv_slots == 0
        && !chip.program.steps.is_empty()
        && chip.program.steps.iter().all(runs)
}

#[inline]
fn form(vals: &[u64], form: &[u32]) -> u64 {
    form.iter().fold(0, |acc, &pin| acc ^ vals[pin as usize])
}

/// Transpose consecutive pins into one little-endian integer per invocation.
fn integers(mut pins: impl ExactSizeIterator<Item = u64>, lanes: usize) -> Vec<Digits> {
    let limbs = pins.len().div_ceil(64);
    let mut out = vec![smallvec::smallvec![0u64; limbs]; lanes];
    for limb in 0..limbs {
        let mut block = [0; 64];
        for (slot, pin) in block.iter_mut().zip(&mut pins) {
            *slot = pin;
        }
        transpose(&mut block);
        for (value, word) in out.iter_mut().zip(block) {
            value[limb] = word;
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

/// Evaluate forms directly into each transpose block.
fn bus_integers(vals: &[u64], bus: &Bus, lanes: usize) -> Vec<Digits> {
    integers(bus.iter().map(|f| form(vals, &f)), lanes)
}

/// A pending frame and the result already consumed by its caller.
/// A frame with only late work has no predicted output.
#[derive(Default)]
pub(super) struct DeferredFrame {
    pub base: usize,
    pub output: smallvec::SmallVec<[u64; 4]>,
}

/// Pin zero holds the unit. The following pins hold the requested prefix of each frame.
fn load(
    chip: &ChipDef,
    witness: &[u64],
    lanes: usize,
    base: impl Fn(usize) -> usize,
    unit: bool,
    pins: usize,
) -> PhaseBuffer<u64> {
    let mut vals = PhaseBuffer::filled(64 * chip.used_words + 1, 0);
    vals[0] = if unit { u64::MAX } else { 0 };
    pack_pins(&mut vals[1..][..pins], lanes, |lane, i| {
        witness[base(lane) + i]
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
pub(super) fn late_ranges(chip: &ChipDef) -> Option<Vec<Range<usize>>> {
    let mut ranges = Vec::new();
    let mut begin = None;
    for (at, step) in chip.program.steps.iter().enumerate() {
        match (step, begin) {
            (Step::LateBegin, _) => begin = Some(at + 1),
            (Step::LateEnd, Some(first)) => {
                ranges.push(first..at);
                begin = None;
            }
            (step, Some(_)) if !runs(step) => return None,
            _ => {}
        }
    }
    (!ranges.is_empty()).then_some(ranges)
}

/// Recompute a whole frame from its inputs, or resume an existing frame
/// at its late ranges. Only whole frames have a predicted output to check.
pub(super) fn fill(
    chip: &ChipDef,
    witness: &[u64],
    frames: &[DeferredFrame],
    unit: bool,
    late: Option<&[Range<usize>]>,
) -> Result<PhaseBuffer<u64>, String> {
    let lanes = frames.len();
    let load_frames = |pins| load(chip, witness, lanes, |i| frames[i].base, unit, pins);
    let vals = if let Some(ranges) = late {
        let mut vals = load_frames(64 * chip.used_words);
        for range in ranges {
            run(&chip.program.steps[range.clone()], &mut vals, lanes)?;
        }
        vals
    } else {
        // Recompute from inputs alone, without reading the prediction.
        let mut vals = load_frames(chip.program.input_bits);
        run(&chip.program.steps, &mut vals, lanes)?;
        let outputs = bus_integers(&vals, &chip.program.output, lanes);
        for (i, frame) in frames.iter().enumerate() {
            if limbs::significant(&outputs[i]) != limbs::significant(&frame.output) {
                return Err(format!(
                    "frame {} does not return the output written ahead of it",
                    chip.name
                ));
            }
        }
        vals
    };
    Ok(store(chip, &vals, lanes))
}

/// Runs `steps`, all of which [`runs`] accepts, on `lanes` slots at once.
fn run(steps: &[Step], vals: &mut [u64], lanes: usize) -> Result<(), String> {
    for step in steps {
        match step {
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
            Step::Products { out_pin, a, b } => {
                for i in 0..a.len() {
                    vals[*out_pin as usize + i] = form(vals, &a.form(i)) & form(vals, &b.form(i));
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
            Step::DivRem(d) => {
                let result = d.evaluate(lanes, |x| bus_integers(vals, x, lanes))?;
                let quot = &mut vals[d.quot_pin as usize..][..d.width as usize];
                pack_pins(quot, lanes, |lane, i| {
                    result[lane].0.get(i).copied().unwrap_or(0)
                });
                if d.rem_pin != 0 {
                    let rem = &mut vals[d.rem_pin as usize..][..d.remainder_bits() as usize];
                    pack_pins(rem, lanes, |lane, i| {
                        result[lane].1.get(i).copied().unwrap_or(0)
                    });
                }
            }
            Step::MersenneFold {
                out_pin,
                in_pin,
                in_bits,
                k,
            } => {
                let pins = &vals[*in_pin as usize..][..*in_bits as usize];
                let inputs = integers(pins.iter().copied(), lanes);
                let dst = &mut vals[*out_pin as usize..][..*k as usize];
                pack_pins(dst, lanes, |lane, _| {
                    limbs::mersenne(&inputs[lane], 0, 1, *in_bits, *k)
                });
            }
            Step::LateBegin | Step::LateEnd => {}
            _ => unreachable!("checked by `runs`"),
        }
    }
    Ok(())
}

/// Each pin carries one bit per invocation. Evaluate the original XOR forms
/// and transpose each packet back to invocation order, including the short tail.
pub(super) fn eval_side(
    chip: &ChipDef,
    witness: &[u64],
    first_base: usize,
    offsets: &[u32],
    pins: &[u32],
    out: &mut [u64],
) {
    let width = chip.packets();
    let lanes = out.len() / width;
    let vals = load(
        chip,
        witness,
        lanes,
        |i| first_base + i * chip.word_stride(),
        witness[0] & 1 != 0,
        64 * chip.used_words,
    );
    for packet in 0..width {
        let bounds = &offsets[64 * packet..=64 * packet + 64];
        if bounds[0] == bounds[64] {
            continue;
        }
        let mut block = [0; 64];
        for (value, pair) in block.iter_mut().zip(bounds.windows(2)) {
            *value = form(&vals, &pins[pair[0] as usize..pair[1] as usize]);
        }
        transpose(&mut block);
        for (frame, value) in out.chunks_exact_mut(width).zip(block) {
            frame[packet] = value;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn quotient_width_is_checked_even_in_a_partial_batch() {
        use crate::r1cs::circuit::{Division, Numerator};
        let d = Division {
            quot_pin: 5,
            rem_pin: 7,
            width: 2,
            modulus: 3u32.into(),
            numerator: Numerator::Linear {
                terms: vec![(1u32.into(), Bus::Span { first: 1, len: 4 })],
                product: None,
            },
        };
        let step = [Step::DivRem(Box::new(d))];
        let mut pins = [0; 10];
        // 11 / 3 fits, 12 / 3 does not. Only active lanes count.
        pack_pins(&mut pins[1..5], 3, |i, _| [11, 7, 12][i]);
        run(&step, &mut pins, 2).unwrap();
        assert_eq!(&pins[5..9], &[1, 3, 2, 1]);
        assert!(
            run(&step, &mut pins, 3)
                .unwrap_err()
                .contains("out of range")
        );
    }

    #[test]
    fn division_matches_arbitrary_precision_across_limb_boundaries() {
        use crate::r1cs::circuit::{Division, Numerator};
        use num_bigint::BigUint;
        let bus = |len| Bus::Span { first: 1, len };
        for bits in [1, 64, 255, 256, 257, 512, 513, 601] {
            for modulus_bits in [2, 255, 256, 257] {
                let modulus = (BigUint::from(1u32) << modulus_bits as usize) - 1u32;
                let x = (BigUint::from(1u32) << bits as usize) - 1u32;
                for (numerator, n) in [
                    (Numerator::Value(bus(bits)), x.clone()),
                    (Numerator::Product(bus(bits), bus(bits)), &x * &x),
                    (
                        Numerator::Linear {
                            terms: vec![(2u32.into(), bus(bits))],
                            product: Some((bus(bits), bus(bits))),
                        },
                        &x * &x + (&x << 1usize),
                    ),
                ] {
                    let d = Division {
                        quot_pin: 1,
                        rem_pin: 0,
                        width: 1300,
                        modulus: modulus.clone(),
                        numerator,
                    };
                    let result = d.evaluate(1, |_| [x.iter_u64_digits().collect()]).unwrap();
                    let (q, r) = &result[0];
                    assert_eq!(limbs::significant(q), (&n / &modulus).to_u64_digits());
                    assert_eq!(limbs::significant(r), (&n % &modulus).to_u64_digits());
                }
            }
        }
    }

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
    fn bus_integers_preserve_each_lane_and_zero_pad_the_last_limb() {
        use crate::r1cs::bus::tests::{Stream, bus};
        let mut stream = Stream(0xe810_516c_82fd_aa36);
        let values: [u64; 129] = std::array::from_fn(|_| stream.next());
        for bits in [0, 1, 63, 64, 65, 257, 513] {
            let operand = bus(&mut stream, bits, 128);
            for lanes in [1, 7, 63, 64] {
                let actual = bus_integers(&values, &operand, lanes);
                assert_eq!(actual.len(), lanes);
                for (i, digits) in actual.iter().enumerate() {
                    let mut expected = vec![0; bits.div_ceil(64)];
                    for (bit, pins) in operand.iter().enumerate() {
                        for &pin in &*pins {
                            let value = (values[pin as usize] >> i) & 1;
                            expected[bit / 64] ^= value << (bit % 64);
                        }
                    }
                    assert_eq!(&digits[..], expected);
                }
            }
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
