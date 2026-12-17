//! Transpose a frame's operand programs into a shared local profile.
//! Both the prover and the verifier use the same lane ordering and factors.
use super::{EMPTY_TILE, PublicFunctional, Tile};
use crate::field::{F128, PrecompR, UnredAcc, apply_u64_byte_table, build_u64_byte_table};
use crate::phase_buffer::PhaseBuffer;
use crate::r1cs::circuit::ChipDef;

pub(super) struct LaneContext {
    factors: [F128; 3],
    lane_weights: [F128; 64],
    table: Box<[[F128; 256]; 8]>,
}

impl LaneContext {
    pub(super) fn lane_sum(&self, mask: u64) -> F128 {
        apply_u64_byte_table(&self.table, mask)
    }

    pub(super) fn new(func: &PublicFunctional) -> Self {
        Self {
            factors: [F128::ONE, func.beta, func.gamma],
            lane_weights: func.lane_weights,
            table: build_u64_byte_table(&func.lane_weights),
        }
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
        for (side, factor) in [&chip.local_a, &chip.local_b, &chip.local_c]
            .into_iter()
            .zip(self.factors)
        {
            let program = side.forward();
            for ((unit_mask, [rotate, broadcast, parity], maps), &xp) in
                program.packets().zip(x_loc)
            {
                if xp == F128::ZERO {
                    continue;
                }
                // Scale the packet once so all three sides share the same lane table.
                let scaled = xp.mul(factor);
                if unit_mask != 0 {
                    unit.mac(scaled, self.lane_sum(unit_mask));
                }
                let packet = PrecompR::new(scaled);
                let weight = |i: usize| packet.mul(self.lane_weights[i]);
                for t in rotate {
                    let word = (t.address / 64) as usize;
                    let shift = t.address % 64;
                    let mut bits = program.mask(t);
                    if shift == 0 && (bits == u64::MAX || bits == u32::MAX as u64) {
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
                    *slot = slot.xor(packet.mul(self.lane_sum(program.mask(t))));
                }
                for map in maps {
                    let word = map.word as usize;
                    let base = (word % 2) * 64;
                    let tile = tiles.tile_mut(word / 2);
                    for (slot, &mask) in tile[base..base + 64].iter_mut().zip(&map.masks) {
                        *slot = slot.xor(packet.mul(self.lane_sum(mask)));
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
