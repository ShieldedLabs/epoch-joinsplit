//! During traversal, compute the outputs needed by callers. After traversal,
//! fill the deferred frames in batches and check every precomputed output.

use super::write_limbs;
use crate::r1cs::{
    bus::read_chunk,
    circuit::{ArgSpan, ChipDef, CircuitLayout, Step},
    limbs,
};

/// Group slots as the walk encounters them. A frame kind defers either its
/// whole program (with a predicted output) or just its late ranges.
#[derive(Default)]
struct Queue {
    field: Option<FieldFrame>,
    late: Vec<(usize, usize)>,
    frames: Vec<DeferredFrame>,
}

#[derive(Default)]
struct DeferredFrame {
    base: usize,
    output: smallvec::SmallVec<[u64; 4]>,
}

pub(super) struct Deferral {
    queues: Vec<Queue>,
}

/// The fewest frames of one kind worth putting off. A batch costs the same for one frame as
/// for 64: between one and six times what the walk spends on one frame, by kind of frame.
const MIN_DEFERRED: usize = 16;

impl Deferral {
    pub(super) fn new(circuit: &CircuitLayout) -> Self {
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
                .collect();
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
#[derive(Clone)]
enum FieldFrame {
    /// `x * y` modulo this modulus; `y` is `x` when there is one input.
    Product(num_bigint::BigUint),
    /// `x * x` over the integers.
    IntegerSquare,
    /// One value per linear combination, `Σ coeffs[j] * x_j` modulo the modulus: the coefficients and the
    /// first local bit of each `x_j`, all of the modulus's width.
    Linear(num_bigint::BigUint, Vec<Vec<(num_bigint::BigUint, usize)>>),
}

/// What `chip` returns, if it is a field frame that can be filled in a batch.
///
/// A product frame is recognized by its name and shape and by its own hint: its output pins
/// must be the remainder that a quotient-and-remainder step writes, and the modulus is that
/// step's. A frame whose hint has been replaced, as a test that forges a witness does, is not
/// a field frame and is filled in the walk like any other. An integer square is recognized
/// by its name and shape alone. Either way the filled frame's output is checked against the
/// one written ahead of it.
fn field_frame(chip: &ChipDef) -> Option<FieldFrame> {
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
        Step::ProductDivRem {
            rem_pin,
            width,
            modulus,
            ..
        }
        | Step::DivRemConst {
            rem_pin,
            width,
            modulus,
            ..
        } if *rem_pin == output && *width as usize >= bits && modulus.bits() as usize <= bits => {
            Some(FieldFrame::Product(modulus.clone()))
        }
        _ => None,
    })
}

/// A frame whose output is, in order, the remainders of its linear quotient hints, each a
/// combination of whole input values. Recognized by its hints alone.
fn linear_frame(chip: &ChipDef) -> Option<FieldFrame> {
    let output = chip.program.output_start_pin?;
    let mut modulus: Option<&num_bigint::BigUint> = None;
    let mut combinations = Vec::new();
    for step in chip.program.steps.iter() {
        let Step::LinearDivRem {
            rem_pin,
            modulus: m,
            coeffs,
            xs,
            product,
            ..
        } = step
        else {
            continue;
        };
        if product.is_some() {
            return None;
        }
        let bits = m.bits() as usize;
        if *modulus.get_or_insert(m) != m
            || *rem_pin as usize != output as usize + bits * combinations.len()
        {
            return None;
        }
        let mut terms = Vec::new();
        for (c, x) in coeffs.iter().zip(xs) {
            // Each operand must be `bits` consecutive input pins.
            let first = x.contiguous()? as usize;
            if x.len() != bits || first - 1 + bits > chip.program.input_bits {
                return None;
            }
            terms.push((c.clone(), first - 1));
        }
        combinations.push(terms);
    }
    let modulus = modulus?;
    (combinations.len() * modulus.bits() as usize == chip.program.output.len())
        .then(|| FieldFrame::Linear(modulus.clone(), combinations))
}

/// `bits` bits of the slot at `base` from local bit `first`, as an integer.
fn read_bits(witness: &[u64], base: usize, first: usize, bits: usize) -> num_bigint::BigUint {
    let limbs: Vec<u32> = (0..bits)
        .step_by(32)
        .map(|at| {
            read_chunk(
                witness,
                base,
                (first + at + 1) as u32,
                32.min(bits - at) as u32,
            ) as u32
        })
        .collect();
    num_bigint::BigUint::new(limbs)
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
    deferral: &mut Deferral,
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
    // Operands of up to 256 bits, as the Pallas frames have, are multiplied and reduced in limbs.
    let narrow = |first: usize, bits: usize| -> Option<limbs::Narrow> {
        (bits <= 256).then(|| {
            let mut out = [0u64; 4];
            for (limb, at) in out.iter_mut().zip((0..bits).step_by(64)) {
                let pin = (first + at + 1) as u32;
                *limb = read_chunk(witness, callee_base, pin, 64.min(bits - at) as u32);
            }
            out
        })
    };
    let fixed: Option<limbs::Wide> = match kind {
        FieldFrame::Linear(..) => None,
        FieldFrame::Product(modulus) => (|| {
            let modulus = limbs::limbs::<4>(modulus)?;
            let x = narrow(0, bits)?;
            let y = if callee.program.input_bits == bits {
                x
            } else {
                narrow(bits, bits)?
            };
            let rest = limbs::div_rem(&limbs::mul(&x, &y), &modulus).1;
            let mut out = [0u64; 8];
            out[..4].copy_from_slice(&rest);
            Some(out)
        })(),
        FieldFrame::IntegerSquare => {
            narrow(0, callee.program.input_bits).map(|x| limbs::mul(&x, &x))
        }
    };
    let output: smallvec::SmallVec<[u64; 4]> = match fixed {
        Some(value) => limbs::significant(&value).into(),
        None => {
            let value = match kind {
                FieldFrame::Product(modulus) => {
                    let x = read_bits(witness, callee_base, 0, bits);
                    if callee.program.input_bits == bits {
                        &x * &x % modulus
                    } else {
                        x * read_bits(witness, callee_base, bits, bits) % modulus
                    }
                }
                FieldFrame::IntegerSquare => {
                    let x = read_bits(witness, callee_base, 0, callee.program.input_bits);
                    &x * &x
                }
                FieldFrame::Linear(modulus, combinations) => {
                    let width = modulus.bits() as usize;
                    let mut value = num_bigint::BigUint::ZERO;
                    for (i, terms) in combinations.iter().enumerate() {
                        let sum: num_bigint::BigUint = terms
                            .iter()
                            .map(|(c, first)| c * read_bits(witness, callee_base, *first, width))
                            .sum();
                        value |= (sum % modulus) << (i * width);
                    }
                    value
                }
            };
            value.iter_u64_digits().collect()
        }
    };
    write_limbs(witness, target.0, target.1, bits as u32, &output);
    queue.frames.push(DeferredFrame {
        base: callee_base,
        output,
    });
    true
}
