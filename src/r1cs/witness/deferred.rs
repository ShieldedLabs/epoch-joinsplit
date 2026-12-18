//! During traversal, compute the outputs needed by callers. After traversal,
//! fill the deferred frames in batches and check every precomputed output.

use super::{read_integer, read_limbs, write_limbs};
use crate::r1cs::{
    circuit::{ArgSpan, Bus, ChipDef, CircuitLayout, Numerator, Step},
    limbs,
};
use num_bigint::BigUint;

/// Group slots as the walk encounters them. A frame kind defers either its
/// whole program (with a predicted output) or just its late ranges.
#[derive(Default)]
struct Queue<'a> {
    field: Option<FieldFrame<'a>>,
    late: Vec<(usize, usize)>,
    frames: Vec<DeferredFrame>,
}

#[derive(Default)]
struct DeferredFrame {
    base: usize,
    output: smallvec::SmallVec<[u64; 4]>,
}

pub(super) struct Deferral<'a> {
    queues: Vec<Queue<'a>>,
}

/// The fewest frames of one kind worth putting off. A batch costs the same for one frame as
/// for 64: between one and six times what the walk spends on one frame, by kind of frame.
const MIN_DEFERRED: usize = 16;

impl<'a> Deferral<'a> {
    pub(super) fn new(circuit: &'a CircuitLayout) -> Self {
        let mut queues: Vec<_> = circuit.defs.iter().map(|_| Queue::default()).collect();
        for group in &circuit.groups {
            if group.invocations >= MIN_DEFERRED {
                let chip = &circuit.defs[group.chip_idx];
                let queue = &mut queues[group.chip_idx];
                queue.field = field_frame(chip);
                if queue.field.is_none() {
                    queue.late = crate::r1cs::sliced::late_ranges(chip).unwrap_or_default();
                }
            }
        }
        Self { queues }
    }

    /// At the start of a late range, record the frame once and jump to its end.
    pub(super) fn late_end(&mut self, kind: usize, base: usize, start: usize) -> Option<usize> {
        let queue = &mut self.queues[kind];
        let pos = queue.late.iter().position(|range| range.0 == start)?;
        if pos == 0 {
            queue.frames.push(DeferredFrame {
                base,
                ..Default::default()
            });
        }
        Some(queue.late[pos].1)
    }

    pub(super) fn finish(
        mut self,
        circuit: &CircuitLayout,
        witness: &mut [u64],
        unit: bool,
    ) -> Result<(), String> {
        use crate::r1cs::sliced::{BATCH, fill};
        use rayon::prelude::*;
        let mut batches = Vec::new();
        for (queue, chip) in self.queues.iter_mut().zip(&circuit.defs) {
            queue.frames.sort_unstable_by_key(|f| f.base);
            assert!(queue.frames.windows(2).all(|p| p[0].base != p[1].base));
            for frames in queue.frames.chunks(BATCH) {
                batches.push((chip, &queue.late, frames));
            }
        }
        // Each batch reads only its own slots. Bound scratch space by writing
        // back a few batches per worker before starting the next round.
        for round in batches.chunks(2 * rayon::current_num_threads()) {
            let filled: Vec<_> = round
                .par_iter()
                .map(|&(chip, late, frames)| {
                    let bases: Vec<_> = frames.iter().map(|f| f.base).collect();
                    fill(chip, witness, &bases, unit, late)
                })
                .collect::<Result<_, _>>()?;
            for (&(chip, late, frames), filled) in round.iter().zip(filled) {
                let words = chip.used_words;
                for (lane, frame) in frames.iter().enumerate() {
                    if late.is_empty()
                        && limbs::significant(&filled.outputs[lane])
                            != limbs::significant(&frame.output)
                    {
                        return Err(format!(
                            "frame {} does not return the output written ahead of it",
                            chip.name
                        ));
                    }
                    witness[frame.base..frame.base + words]
                        .copy_from_slice(&filled.words[lane * words..(lane + 1) * words]);
                }
            }
        }
        Ok(())
    }
}

/// Frames whose output is a known function of their inputs. The walk writes that output
/// directly, so that nothing later in the walk waits for the frame, and the frames are filled
/// afterwards in batches, where their own hints are checked against it.
enum FieldFrame<'a> {
    /// `x * y` modulo this modulus; `y` is `x` when there is one input.
    Product(&'a BigUint),
    /// `x * x` over the integers.
    IntegerSquare,
    /// Remainders of whole-input linear combinations, in output order.
    Linear(&'a BigUint, Vec<&'a [(BigUint, Bus)]>),
}

/// What `chip` returns, if it is a field frame that can be filled in a batch.
///
/// A product frame is recognized by its name and shape and by its own hint: its output pins
/// must be the remainder that a quotient-and-remainder step writes, and the modulus is that
/// step's. A frame whose hint has been replaced, as a test that forges a witness does, is not
/// a field frame and is filled in the walk like any other. An integer square is recognized
/// by its name and shape alone. Either way the filled frame's output is checked against the
/// one written ahead of it.
fn field_frame(chip: &ChipDef) -> Option<FieldFrame<'_>> {
    if !crate::r1cs::sliced::eligible(chip) {
        return None;
    }
    let bits = chip.program.output.len();
    let name = chip.name.as_str();
    if name.starts_with("integerSquare") {
        return (bits == 2 * chip.program.input_bits).then_some(FieldFrame::IntegerSquare);
    }
    if let Some(linear) = linear_frame(chip) {
        return Some(linear);
    }
    let product = (name == "pallasMul" && chip.program.input_bits == 2 * bits)
        || (name == "pallasSquare" && chip.program.input_bits == bits);
    let output = chip.program.output_start_pin.filter(|_| product)?;
    chip.program.steps.iter().find_map(|step| match step {
        Step::DivRem(d)
            if !matches!(d.numerator, Numerator::Linear { .. })
                && d.rem_pin == output
                && d.width as usize >= bits
                && d.modulus.bits() as usize <= bits =>
        {
            Some(FieldFrame::Product(&d.modulus))
        }
        _ => None,
    })
}

/// A frame whose output is, in order, the remainders of its linear quotient hints, each a
/// combination of whole input values. Recognized by its hints alone.
fn linear_frame(chip: &ChipDef) -> Option<FieldFrame<'_>> {
    let output = chip.program.output_start_pin?;
    let mut modulus: Option<&BigUint> = None;
    let mut combinations = Vec::new();
    for step in chip.program.steps.iter() {
        let Step::DivRem(d) = step else { continue };
        let Numerator::Linear {
            terms: inputs,
            product,
        } = &d.numerator
        else {
            continue;
        };
        if product.is_some() {
            return None;
        }
        let m = &d.modulus;
        let bits = m.bits() as usize;
        if *modulus.get_or_insert(m) != m
            || d.rem_pin as usize != output as usize + bits * combinations.len()
        {
            return None;
        }
        for (_, x) in inputs {
            // Each operand must be `bits` consecutive input pins.
            let first = x.contiguous()? as usize;
            if x.len() != bits || first - 1 + bits > chip.program.input_bits {
                return None;
            }
        }
        combinations.push(inputs.as_slice());
    }
    let modulus = modulus?;
    (combinations.len() * modulus.bits() as usize == chip.program.output.len())
        .then_some(FieldFrame::Linear(modulus, combinations))
}

impl FieldFrame<'_> {
    /// Predict the result from the caller's inputs. The completed frame is
    /// checked against this value before any of its witness is written back.
    fn predict(
        &self,
        witness: &[u64],
        base: usize,
        inputs: usize,
        bits: usize,
    ) -> smallvec::SmallVec<[u64; 4]> {
        // Recognition has checked that all operands are whole, nonconstant
        // input spans. None reads the frame's unit pin.
        let integer = |x: &Bus| read_integer(1, witness, base, x);
        let (width, modulus) = match *self {
            Self::IntegerSquare => (inputs, None),
            Self::Product(m) => (bits, Some(m)),
            Self::Linear(m, ref combinations) => {
                let mut value = BigUint::ZERO;
                for (i, terms) in combinations.iter().enumerate() {
                    let sum: BigUint = terms.iter().map(|(c, x)| c * integer(x)).sum();
                    value |= (sum % m) << (i * m.bits() as usize);
                }
                return value.iter_u64_digits().collect();
            }
        };
        let operand = |first| Bus::Span {
            first,
            len: width as u32,
        };
        let x = operand(1);
        let y = operand((inputs - width + 1) as u32);
        let narrow = |x| read_limbs::<4>(1, witness, base, x);
        if let (Some(a), Some(b)) = (narrow(&x), narrow(&y)) {
            let product = limbs::mul(&a, &b);
            // A product frame's modulus fits its operand width.
            return match modulus {
                Some(m) => {
                    let d = limbs::limbs(m).expect("checked field width");
                    limbs::significant(&limbs::div_rem(&product, &d).1).into()
                }
                None => limbs::significant(&product).into(),
            };
        }
        let mut value = integer(&x) * integer(&y);
        if let Some(m) = modulus {
            value %= m;
        }
        value.iter_u64_digits().collect()
    }
}

/// For a call whose inputs are in place in a slot that stays where it is: if the callee is a
/// field frame, writes its output where the caller will read it, records the frame, and
/// returns true. The output goes to the callee's output pins when they are contiguous, and
/// otherwise to the caller's return pins, which is only possible when no later call reads
/// this one's output directly.
pub(super) fn defer_call(
    circuit: &CircuitLayout,
    caller: &ChipDef,
    site_idx: usize,
    caller_base: usize,
    callee_base: usize,
    witness: &mut [u64],
    deferral: &mut Deferral<'_>,
) -> bool {
    let site = &caller.program.calls[site_idx];
    let callee_idx = site.callee_idx as usize;
    let callee = &circuit.defs[callee_idx];
    let queue = &mut deferral.queues[callee_idx];
    let Some(kind) = &queue.field else {
        return false;
    };
    let bits = callee.program.output.len();
    let target = match callee.program.output_start_pin {
        Some(pin) => (callee_base, pin),
        None => {
            let read_later = caller.program.calls.iter().any(|other| {
                other.arg_spans.iter().any(|span| {
                    matches!(span, ArgSpan::ChildOut { call_idx, .. } if *call_idx as usize == site_idx)
                })
            });
            if read_later
                || site.ret_pin == 0
                || site.ret_bits as usize != bits
                || !site.expected.is_empty()
            {
                return false;
            }
            (caller_base, site.ret_pin)
        }
    };
    let output = kind.predict(witness, callee_base, callee.program.input_bits, bits);
    write_limbs(witness, target.0, target.1, bits as u32, &output);
    queue.frames.push(DeferredFrame {
        base: callee_base,
        output,
    });
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn deferred_products_match_their_inputs_at_word_boundaries() {
        for width in [1usize, 63, 64, 65, 255, 256, 257, 513] {
            let x = (BigUint::from(1u32) << width) - 1u32;
            let y = &x >> 1usize;
            let m = &y + 1u32;
            let mut frame = vec![u64::MAX; 1 + (2 * width).div_ceil(64)];
            super::super::write_integer(&mut frame, 1, 1, width as u32, &x);
            super::super::write_integer(&mut frame, 1, width as u32 + 1, width as u32, &y);
            let product = FieldFrame::Product(&m);
            for (kind, inputs, bits, expected) in [
                (&product, 2 * width, width, &x * &y % &m),
                (&product, width, width, &x * &x % &m),
                (&FieldFrame::IntegerSquare, width, 2 * width, &x * &x),
            ] {
                let result = kind.predict(&frame, 1, inputs, bits);
                assert_eq!(limbs::significant(&result), expected.to_u64_digits());
            }
        }
    }
}
