//! Honest large-circuit operands. Read frame-local A and B expressions in tiles.
//! C agrees with their bitwise product on Boolean lanes; the verifier still
//! binds the actual C matrix in the final witness functional.

use crate::field::F128;
use crate::phase_buffer::PhaseBuffer;
use crate::r1cs::WitnessView;
use crate::r1cs::circuit::CircuitLayout;
use crate::r1cs::forward::ForwardSide;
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
        let plan = PacketPlan::new(circuit, witness);
        plan.store(columns.each_mut().map(|v| F128::words_mut(v)));
        Self {
            columns,
            live: plan.live,
        }
    }

    pub fn words(&self) -> [&[u64]; 3] {
        self.columns.each_ref().map(|v| F128::words(v))
    }
}

#[derive(Default)]
struct FrameBatch {
    eight: Vec<[u64; 8]>,
    four: Vec<[u64; 4]>,
    two: Vec<[u64; 2]>,
}

struct PacketPlan<'a> {
    circuit: &'a CircuitLayout,
    witness: WitnessView<'a>,
    tile: usize,
    live: usize,
    programs: Vec<Option<[&'a ForwardSide; 2]>>,
}
impl<'a> PacketPlan<'a> {
    fn new(circuit: &'a CircuitLayout, witness: WitnessView<'a>) -> Self {
        // Both the invocation width and its logical base are dyadically aligned.
        // A tile boundary therefore never splits an invocation.
        let mut tile = 8192;
        let mut live = 0;

        let mut programs: Vec<_> = (0..circuit.defs.len()).map(|_| None).collect();
        for g in &circuit.groups {
            programs[g.chip_idx].get_or_insert_with(|| {
                let chip = &circuit.defs[g.chip_idx];
                [chip.local_a.forward(), chip.local_b.forward()]
            });
            let width = circuit.defs[g.chip_idx].packets();
            tile = tile.max(width);
            live = live.max(g.packet_base + g.invocations * width);
        }
        tile = tile.min(circuit.num_packets());
        Self {
            circuit,
            witness,
            tile,
            live,
            programs,
        }
    }
    // Transpose a batch of frame invocations so each operand instruction
    // reads all N witness values together. The output stays in packet order.
    fn batch<const N: usize>(
        &self,
        g: &crate::r1cs::circuit::ChipGroup,
        offset: usize,
        unit: u64,
        dst: [&mut [u64]; 2],
        interleaved: &mut Vec<[u64; N]>,
    ) {
        let chip = &self.circuit.defs[g.chip_idx];
        let width = chip.packets();
        let first = (offset - g.packet_base) / width;
        interleaved.resize(chip.used_words, [0; N]);
        for j in 0..N {
            let frame = self.witness.frame_words(
                g.word_base + (first + j) * chip.word_stride(),
                chip.used_words,
            );
            for (v, &w) in interleaved.iter_mut().zip(frame) {
                v[j] = w;
            }
        }
        let programs = self.programs[g.chip_idx].unwrap();
        for (side, out) in programs.into_iter().zip(dst) {
            side.emit_lanes(interleaved, unit, |k, values| {
                for j in 0..N {
                    out[j * width + k] = values[j];
                }
            });
        }
    }

    fn read(&self, index: usize, a: &mut [u64], b: &mut [u64], scratch: &mut FrameBatch) {
        let unit = self.witness.pair(0).lo() & 1;
        let start = index * self.tile;
        for g in &self.circuit.groups {
            let chip = &self.circuit.defs[g.chip_idx];
            let width = chip.packets();
            let lo = start.max(g.packet_base);
            let hi = (start + self.tile).min(g.packet_base + g.invocations * width);
            if lo >= hi {
                continue;
            }
            let [side_a, side_b] = self.programs[g.chip_idx].as_ref().unwrap();
            let mut offset = lo;
            while hi - offset >= 8 * width {
                let base = offset - start;
                self.batch(
                    g,
                    offset,
                    unit,
                    [&mut a[base..], &mut b[base..]],
                    &mut scratch.eight,
                );
                offset += 8 * width;
            }
            if hi - offset >= 4 * width {
                let base = offset - start;
                self.batch(
                    g,
                    offset,
                    unit,
                    [&mut a[base..], &mut b[base..]],
                    &mut scratch.four,
                );
                offset += 4 * width;
            }
            if hi - offset >= 2 * width {
                let base = offset - start;
                self.batch(
                    g,
                    offset,
                    unit,
                    [&mut a[base..], &mut b[base..]],
                    &mut scratch.two,
                );
                offset += 2 * width;
            }
            if offset < hi {
                let invocation = (offset - g.packet_base) / width;
                let words = self.witness.frame_words(
                    g.word_base + invocation * chip.word_stride(),
                    chip.used_words,
                );
                let local = offset - start;
                side_a.emit(words, unit, &mut a[local..local + width]);
                side_b.emit(words, unit, &mut b[local..local + width]);
            }
        }
    }

    /// Fresh zeroed columns preserve gaps between groups and trailing padding.
    /// For an honest witness C equals A & B. The switch still binds the actual C forms.
    fn store(&self, [a, b, c]: [&mut [u64]; 3]) {
        a.par_chunks_mut(self.tile)
            .zip(b.par_chunks_mut(self.tile))
            .zip(c.par_chunks_mut(self.tile))
            .take(self.live.div_ceil(self.tile))
            .enumerate()
            .for_each_init(FrameBatch::default, |interleaved, (i, ((a, b), c))| {
                self.read(i, a, b, interleaved);
                for ((x, y), z) in a.iter().zip(b).zip(c) {
                    *z = *x & *y;
                }
            });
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
