//! Transpose a frame's operand programs into a shared local profile.
//! Both the prover and the verifier use the same lane ordering and factors.
use super::{EMPTY_TILE, PublicFunctional, Tile};
use crate::field::{F128, PrecompR, UnredAcc, apply_u64_byte_table, build_u64_byte_table};
use crate::phase_buffer::PhaseBuffer;
use crate::r1cs::circuit::ChipDef;

struct LaneTable {
    factor: F128,
    lane: Box<[PrecompR; 64]>,
    table: Box<[[F128; 256]; 8]>,
}

pub(super) struct LaneContext([LaneTable; 3]);

impl LaneContext {
    /// The first operand table contains the unscaled lane weights.
    pub(super) fn lane_sum(&self, mask: u64) -> F128 {
        apply_u64_byte_table(&self.0[0].table, mask)
    }

    pub(super) fn new(func: &PublicFunctional) -> Self {
        Self([F128::ONE, func.beta, func.gamma].map(|factor| {
            let weights = if factor == F128::ONE {
                func.lane_weights
            } else {
                func.lane_weights.map(|w| w.mul(factor))
            };
            LaneTable {
                factor,
                lane: Box::new(weights.map(PrecompR::new)),
                table: build_u64_byte_table(&weights),
            }
        }))
    }
}

/// Tiles for one frame group, packed in first-use order. The frame's
/// word count bounds the number of distinct tiles before the walk starts.
pub(super) struct FrameTiles {
    index_of: Vec<usize>,
    items: PhaseBuffer<Tile>,
    len: usize,
}

impl FrameTiles {
    fn new(chip: &ChipDef) -> Self {
        let capacity = chip.used_words.div_ceil(2);
        Self {
            index_of: vec![usize::MAX; capacity],
            items: PhaseBuffer::filled(capacity, EMPTY_TILE),
            len: 0,
        }
    }

    #[inline]
    pub(super) fn tile_mut(&mut self, p: usize) -> &mut [F128; 128] {
        let slot = &mut self.index_of[p];
        if *slot == usize::MAX {
            *slot = self.len;
            self.items[self.len].0 = p;
            self.len += 1;
        }
        &mut self.items[*slot].1
    }

    pub(super) fn into_active_words(mut self) -> PhaseBuffer<Tile> {
        self.items.truncate(self.len);
        self.items
    }

    pub(super) fn active_words(&self) -> &[Tile] {
        &self.items[..self.len]
    }
}

/// Shared word profiles and the contribution of the public unit bit.
pub(super) struct StructuredLocalMeta {
    pub whole64_words: Vec<(usize, F128)>,
    pub lo32_words: Vec<(usize, F128)>,
    pub d_pin0: F128,
}

impl LaneContext {
    pub(super) fn transpose(
        &self,
        chip: &ChipDef,
        x_loc: &[F128],
    ) -> (StructuredLocalMeta, FrameTiles) {
        let mut tiles = FrameTiles::new(chip);
        let mut whole64 = vec![F128::ZERO; chip.used_words];
        let mut lo32 = vec![F128::ZERO; chip.used_words];
        let mut unit = UnredAcc::default();
        for (side, lanes) in [&chip.local_a, &chip.local_b, &chip.local_c]
            .into_iter()
            .zip(&self.0)
        {
            let factor = lanes.factor;
            let lane = &lanes.lane;
            let table = &lanes.table;
            let program = side.forward();
            for ((unit_mask, [rotate, broadcast, parity], maps), &xp) in
                program.packets().zip(x_loc)
            {
                if xp == F128::ZERO {
                    continue;
                }
                if unit_mask != 0 {
                    unit.mac(xp, apply_u64_byte_table(table, unit_mask));
                }
                let scaled = if factor == F128::ONE {
                    xp
                } else {
                    xp.mul(factor)
                };
                // Whole-word accumulators already use a shared scale. For
                // the remaining terms, cache the 64 scaled weights only
                // when the direct walk would do more multiplications.
                let whole =
                    |shift, mask| shift == 0 && (mask == u64::MAX || mask == u32::MAX as u64);
                let touched = rotate.iter().fold(parity.len(), |n, t| {
                    let mask = program.mask(t);
                    if whole(t.address % 64, mask) {
                        n
                    } else {
                        n + mask.count_ones() as usize
                    }
                });
                let weights: Option<[F128; 64]> =
                    (touched > 64).then(|| std::array::from_fn(|i| lane[i].mul(xp)));
                let weight = |i: usize| weights.as_ref().map_or_else(|| lane[i].mul(xp), |w| w[i]);
                for t in rotate {
                    let word = (t.address / 64) as usize;
                    let shift = t.address % 64;
                    let mut bits = program.mask(t);
                    if whole(shift, bits) {
                        let weights = if bits == u64::MAX {
                            &mut whole64
                        } else {
                            &mut lo32
                        };
                        weights[word] = weights[word].xor(scaled);
                    } else {
                        let tile = tiles.tile_mut(word / 2);
                        while bits != 0 {
                            let out = bits.trailing_zeros();
                            bits &= bits - 1;
                            let dst = (word % 2) * 64 + (out.wrapping_sub(shift) % 64) as usize;
                            tile[dst] = tile[dst].xor(weight(out as usize));
                        }
                    }
                }
                for t in broadcast {
                    let q = t.address as usize;
                    let slot = &mut tiles.tile_mut(q / 128)[q % 128];
                    *slot = slot.xor(xp.mul(apply_u64_byte_table(table, program.mask(t))));
                }
                for map in maps {
                    let word = map.word as usize;
                    let base = (word % 2) * 64;
                    let tile = tiles.tile_mut(word / 2);
                    for (slot, &mask) in tile[base..base + 64].iter_mut().zip(&map.masks) {
                        *slot = slot.xor(xp.mul(apply_u64_byte_table(table, mask)));
                    }
                }
                for t in parity {
                    let w = weight((t.address % 64) as usize);
                    let word = (t.address / 64) as usize;
                    let tile = tiles.tile_mut(word / 2);
                    let mut bits = program.mask(t);
                    while bits != 0 {
                        let bit = bits.trailing_zeros() as usize;
                        bits &= bits - 1;
                        let i = (word % 2) * 64 + bit;
                        tile[i] = tile[i].xor(w);
                    }
                }
            }
        }
        let nonzero = |words: Vec<F128>| {
            words
                .into_iter()
                .enumerate()
                .filter(|&(_, v)| v != F128::ZERO)
                .collect()
        };
        let meta = StructuredLocalMeta {
            whole64_words: nonzero(whole64),
            lo32_words: nonzero(lo32),
            d_pin0: unit.reduce(),
        };
        (meta, tiles)
    }
}
