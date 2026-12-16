//! During traversal, compute the outputs needed by callers. After traversal,
//! fill the deferred frames in batches and check every precomputed output.

use super::write_limbs;
use crate::r1cs::{
    bus::read_chunk,
    circuit::{ArgSpan, ChipDef, CircuitLayout, Step},
    limbs,
};

/// A field frame whose filling is put off until the frame tree has been walked.
struct DeferredFrame {
    chip_idx: usize,
    /// The first word of its slot.
    base: usize,
    /// Its output, written ahead of the frame: its significant 64-bit limbs.
    output: smallvec::SmallVec<[u64; 4]>,
}

pub(super) struct Deferral {
    frames: Vec<DeferredFrame>,
    /// By frame kind: what it returns, if its frames are put off.
    kinds: Vec<Option<FieldFrame>>,
    /// Frames whose late step ranges are put off: the frame kind and the first word of the
    /// slot.
    late: Vec<(usize, usize)>,
    /// By frame kind: its late ranges, if they are put off.
    late_kinds: Vec<Option<Vec<(usize, usize)>>>,
}

/// The fewest frames of one kind worth putting off. A batch costs the same for one frame as
/// for 64: between one and six times what the walk spends on one frame, by kind of frame.
const MIN_DEFERRED: usize = 16;

impl Deferral {
    /// Puts off the field frames that the circuit has at least `MIN_DEFERRED` of.
    pub(super) fn new(circuit: &CircuitLayout) -> Self {
        let mut kinds = vec![None; circuit.defs.len()];
        let mut late_kinds = vec![None; circuit.defs.len()];
        for group in &circuit.groups {
            if group.invocations >= MIN_DEFERRED {
                let chip = &circuit.defs[group.chip_idx];
                kinds[group.chip_idx] = field_frame(chip);
                if kinds[group.chip_idx].is_none() {
                    late_kinds[group.chip_idx] = crate::r1cs::sliced::late_ranges(chip);
                }
            }
        }
        Self {
            frames: Vec::new(),
            kinds,
            late: Vec::new(),
            late_kinds,
        }
    }

    /// At the start of a late range, record the frame once and jump to its end.
    pub(super) fn late_end(&mut self, kind: usize, base: usize, start: usize) -> Option<usize> {
        let ranges = self.late_kinds[kind].as_ref()?;
        let pos = ranges.iter().position(|range| range.0 == start)?;
        if pos == 0 {
            self.late.push((kind, base));
        }
        Some(ranges[pos].1)
    }

    pub(super) fn finish(
        self,
        circuit: &CircuitLayout,
        witness: &mut [u64],
        unit: bool,
    ) -> Result<(), String> {
        fill_deferred(circuit, witness, self.frames, unit)?;
        fill_late(circuit, witness, self.late, &self.late_kinds, unit);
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
    let bits = chip.output.len();
    let name = chip.name.as_str();
    if name.starts_with("integerSquare") {
        return (bits == 2 * chip.input_bits).then_some(FieldFrame::IntegerSquare);
    }
    if let Some(linear) = linear_frame(chip) {
        return Some(linear);
    }
    let product = (name == "pallasMul" && chip.input_bits == 2 * bits)
        || (name == "pallasSquare" && chip.input_bits == bits);
    let output = chip.output_start_pin.filter(|_| product)?;
    chip.steps.iter().find_map(|step| match step {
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
    let output = chip.output_start_pin?;
    let mut modulus: Option<&num_bigint::BigUint> = None;
    let mut combinations = Vec::new();
    for step in &chip.steps {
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
            if x.len() != bits || first - 1 + bits > chip.input_bits {
                return None;
            }
            terms.push((c.clone(), first - 1));
        }
        combinations.push(terms);
    }
    let modulus = modulus?;
    (combinations.len() * modulus.bits() as usize == chip.output.len())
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
    words: bool,
) -> bool {
    let site = &caller.calls[site_idx];
    let callee_idx = site.callee_idx as usize;
    let callee = &circuit.defs[callee_idx];
    let Some(kind) = &deferral.kinds[callee_idx] else {
        return false;
    };
    let bits = callee.output.len();
    let target = match callee.output_start_pin {
        Some(pin) => (callee_base, pin),
        None => {
            let read_later = caller.calls.iter().any(|other| {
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
        (words && bits <= 256).then(|| {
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
            let y = if callee.input_bits == bits {
                x
            } else {
                narrow(bits, bits)?
            };
            let rest = limbs::div_rem(&limbs::mul(&x, &y), &modulus).1;
            let mut out = [0u64; 8];
            out[..4].copy_from_slice(&rest);
            Some(out)
        })(),
        FieldFrame::IntegerSquare => narrow(0, callee.input_bits).map(|x| limbs::mul(&x, &x)),
    };
    let output: smallvec::SmallVec<[u64; 4]> = match fixed {
        Some(value) => limbs::significant(&value).into(),
        None => {
            let value = match kind {
                FieldFrame::Product(modulus) => {
                    let x = read_bits(witness, callee_base, 0, bits);
                    if callee.input_bits == bits {
                        &x * &x % modulus
                    } else {
                        x * read_bits(witness, callee_base, bits, bits) % modulus
                    }
                }
                FieldFrame::IntegerSquare => {
                    let x = read_bits(witness, callee_base, 0, callee.input_bits);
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
    deferral.frames.push(DeferredFrame {
        chip_idx: callee_idx,
        base: callee_base,
        output,
    });
    true
}

/// Runs the late step ranges that the walk put off, in batches of slots of one frame kind.
/// Each batch reads the whole slots, which the walk has finished, and writes them back
/// with the pins of all the kind's ranges filled in. A slot is in exactly one batch.
fn fill_late(
    circuit: &CircuitLayout,
    witness: &mut [u64],
    mut late: Vec<(usize, usize)>,
    ranges: &[Option<Vec<(usize, usize)>>],
    unit: bool,
) {
    use crate::r1cs::sliced::{BATCH, fill_late};
    use rayon::prelude::*;
    late.sort_unstable();
    assert!(late.windows(2).all(|pair| pair[0] != pair[1]));
    let batches: Vec<&[(usize, usize)]> = late
        .chunk_by(|a, b| a.0 == b.0)
        .flat_map(|kind| kind.chunks(BATCH))
        .collect();
    for round in batches.chunks(64) {
        let shared: &[u64] = witness;
        let filled: Vec<_> = round
            .par_iter()
            .map(|batch| {
                let bases: Vec<usize> = batch.iter().map(|&(_, base)| base).collect();
                let kind = batch[0].0;
                let ranges = ranges[kind].as_ref().unwrap();
                fill_late(&circuit.defs[kind], ranges, shared, &bases, unit)
            })
            .collect();
        for (batch, filled) in round.iter().zip(filled) {
            let words = circuit.defs[batch[0].0].used_words;
            for (lane, &(_, base)) in batch.iter().enumerate() {
                witness[base..base + words]
                    .copy_from_slice(&filled[lane * words..(lane + 1) * words]);
            }
        }
    }
}

/// Fills the deferred frames, [`sliced::BATCH`](crate::r1cs::sliced::BATCH) of one kind at a time,
/// on the current thread pool. Each batch only reads the witness; its frames are written back
/// afterwards. A frame whose own output differs from the one written ahead is an error.
fn fill_deferred(
    circuit: &CircuitLayout,
    witness: &mut [u64],
    mut frames: Vec<DeferredFrame>,
    unit: bool,
) -> Result<(), String> {
    use crate::r1cs::sliced::{BATCH, fill};
    use rayon::prelude::*;
    frames.sort_by_key(|frame| frame.chip_idx);
    let batches: Vec<&[DeferredFrame]> = frames
        .chunk_by(|a, b| a.chip_idx == b.chip_idx)
        .flat_map(|kind| kind.chunks(BATCH))
        .collect();
    // A few batches per worker at a time, so that the filled words held before they are
    // written back stay small beside the witness.
    let round = 2 * rayon::current_num_threads();
    for round in batches.chunks(round) {
        let shared: &[u64] = witness;
        let filled: Vec<_> = round
            .par_iter()
            .map(|batch| {
                let chip_idx = batch[0].chip_idx;
                let bases: Vec<usize> = batch.iter().map(|frame| frame.base).collect();
                fill(&circuit.defs[chip_idx], shared, &bases, unit)
            })
            .collect();
        for (batch, filled) in round.iter().zip(filled) {
            let chip = &circuit.defs[batch[0].chip_idx];
            let words = chip.used_words;
            for (lane, frame) in batch.iter().enumerate() {
                let trim = limbs::significant;
                if trim(&filled.outputs[lane]) != trim(&frame.output) {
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
