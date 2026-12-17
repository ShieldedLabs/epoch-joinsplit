//! Honest large-circuit operands. Read frame-local A and B expressions in tiles.
//! C agrees with their bitwise product on Boolean lanes; the verifier still
//! binds the actual C matrix in the final witness functional.

use crate::field::F128;
use crate::phase_buffer::PhaseBuffer;
use crate::r1cs::WitnessView;
use crate::r1cs::circuit::CircuitLayout;
use rayon::prelude::*;

/// Each column starts as packed u64 constraint values. The first fold replaces
/// every pair of words with a single F128 in the same 16 bytes.
pub(super) struct PacketColumns {
    pub columns: [PhaseBuffer<F128>; 3],
    pub live: usize,
}

impl PacketColumns {
    pub fn evaluate(circuit: &CircuitLayout, witness: WitnessView<'_>) -> Self {
        let mut columns =
            std::array::from_fn(|_| PhaseBuffer::zeroed_field(circuit.num_packets() / 2));
        // Invocation widths and starting offsets are dyadically aligned,
        // so a tile at least as wide as each invocation never splits one.
        // Eight invocations of a 2,048-packet frame fit in one tile.
        let mut tile = 16_384;
        let mut live = 0;
        for g in &circuit.groups {
            let width = circuit.defs[g.chip_idx].packets();
            tile = tile.max(width);
            live = live.max(g.packet_base + g.invocations * width);
        }

        // Fresh zeroed columns preserve gaps and trailing padding.
        let [a, b, c] = columns.each_mut().map(|v| F128::words_mut(v));
        (
            a.par_chunks_mut(tile),
            b.par_chunks_mut(tile),
            c.par_chunks_mut(tile),
        )
            .into_par_iter()
            .take(live.div_ceil(tile))
            .enumerate()
            .for_each_init(Vec::new, |scratch, (i, (a, b, c))| {
                evaluate_tile(circuit, witness, i * tile, a, b, scratch);
                for ((x, y), z) in a.iter().zip(b).zip(c) {
                    *z = *x & *y;
                }
            });
        Self { columns, live }
    }

    pub fn words(&self) -> [&[u64]; 3] {
        self.columns.each_ref().map(|v| F128::words(v))
    }
}

const BATCH: usize = 8;

fn evaluate_tile(
    circuit: &CircuitLayout,
    witness: WitnessView<'_>,
    start: usize,
    a: &mut [u64],
    b: &mut [u64],
    scratch: &mut Vec<[u64; BATCH]>,
) {
    let unit = witness.pair(0).lo() & 1;
    for g in &circuit.groups {
        let chip = &circuit.defs[g.chip_idx];
        let width = chip.packets();
        let lo = start.max(g.packet_base);
        let hi = (start + a.len()).min(g.packet_base + g.invocations * width);
        if lo >= hi {
            continue;
        }
        let first = (lo - g.packet_base) / width;
        let count = (hi - lo) / width;
        let frame = |i| {
            witness.frame_words(
                g.word_base + (first + i) * chip.word_stride(),
                chip.used_words,
            )
        };
        let mut sides = [
            (chip.local_a.forward(), &mut a[lo - start..hi - start]),
            (chip.local_b.forward(), &mut b[lo - start..hi - start]),
        ];

        // Transpose full batches so each instruction reads eight invocations
        // together. A short tail uses the same compiled program directly.
        let mut i = 0;
        while i + BATCH <= count {
            scratch.resize(chip.used_words, [0; BATCH]);
            for j in 0..BATCH {
                for (v, &w) in scratch.iter_mut().zip(frame(i + j)) {
                    v[j] = w;
                }
            }
            for (side, out) in &mut sides {
                side.emit_lanes(scratch, unit, |k, values| {
                    for j in 0..BATCH {
                        out[(i + j) * width + k] = values[j];
                    }
                });
            }
            i += BATCH;
        }
        for j in i..count {
            let words = frame(j);
            for (side, out) in &mut sides {
                side.emit(words, unit, &mut out[j * width..(j + 1) * width]);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::r1cs::{KernelCircuit, WitnessGenerator, pack_witness_f128};
    use crate::recovery::parse_public_words;

    #[test]
    #[ignore = "needs the pinned circuits/recovery.iwk"]
    fn recovery_batches_match_all_three_matrices() -> Result<(), String> {
        let kernel = KernelCircuit::load("circuits/recovery.iwk")?;
        let public = parse_public_words(include_bytes!("../../fixtures/recovery/public.bin"))?;
        let circuit = kernel.layout();
        let mut dense = vec![0; circuit.num_words()];
        kernel.fill(
            &public,
            include_bytes!("../../fixtures/recovery/private.bin"),
            &mut dense,
        )?;
        let packed = pack_witness_f128(&dense);
        let columns = PacketColumns::evaluate(circuit, WitnessView::dense(&packed));
        // Read C independently. Computing it again as A & B would miss a
        // misplaced operand even if both evaluation paths agreed on A and B.
        let (a, b, c) = circuit.eval_abc(&dense);
        for (name, (got, want)) in ["A", "B", "C"]
            .into_iter()
            .zip(columns.words().into_iter().zip([a, b, c]))
        {
            assert_eq!(got.len(), want.len());
            if let Some(i) = got.iter().zip(&want).position(|(x, y)| x != y) {
                panic!("matrix {name}, packet {i}: {} != {}", got[i], want[i]);
            }
        }
        Ok(())
    }
}
