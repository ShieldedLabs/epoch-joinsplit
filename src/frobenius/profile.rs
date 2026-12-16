//! Transpose a frame's operand programs into a shared local profile.
//! Both the prover and the verifier use the same lane ordering and factors.
use super::PublicFunctional;
use crate::field::{F128, PrecompR, UnredAcc, apply_u64_byte_table, build_u64_byte_table};
use crate::phase_buffer::PhaseBuffer;
use crate::r1cs::circuit::{ChipDef, CircuitLayout};

struct LaneTable {
    factor: F128,
    lane: Box<[PrecompR; 64]>,
    table: Box<[[F128; 256]; 8]>,
}

pub(super) struct LaneContext([LaneTable; 3]);

impl LaneContext {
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

/// Reuse active tiles and reset only the entries touched by the previous group.
pub(super) struct TileScratch {
    index_of: Vec<u32>,
    items: PhaseBuffer<(usize, [F128; 128])>,
    active_len: usize,
    w64_acc: Vec<F128>,
    lo32_acc: Vec<F128>,
}

impl TileScratch {
    pub(super) fn new() -> Self {
        Self {
            index_of: Vec::new(),
            items: Default::default(),
            active_len: 0,
            w64_acc: Vec::new(),
            lo32_acc: Vec::new(),
        }
    }

    pub fn ensure_circuit(&mut self, circuit: &CircuitLayout) {
        let max_used = circuit.defs.iter().map(|d| d.used_words).max().unwrap_or(0);
        let max_p = max_used.div_ceil(2);
        for &(p, _) in &self.items[..self.active_len] {
            if p < self.index_of.len() {
                self.index_of[p] = u32::MAX;
            }
        }
        self.active_len = 0;
        if self.index_of.len() < max_p {
            self.index_of.resize(max_p, u32::MAX);
        }
        if self.w64_acc.len() < max_used {
            self.w64_acc.resize(max_used, F128::ZERO);
        }
        if self.lo32_acc.len() < max_used {
            self.lo32_acc.resize(max_used, F128::ZERO);
        }
    }

    #[inline]
    fn begin_chip(&mut self, used_words: usize) {
        for &(p, _) in &self.items[..self.active_len] {
            self.index_of[p] = u32::MAX;
        }
        self.active_len = 0;
        self.w64_acc[..used_words].fill(F128::ZERO);
        self.lo32_acc[..used_words].fill(F128::ZERO);
    }

    #[inline]
    pub fn tile_mut(&mut self, p: usize) -> &mut [F128; 128] {
        let idx = self.index_of[p];
        if idx == u32::MAX {
            let new_idx = self.active_len;
            self.active_len += 1;
            self.index_of[p] = new_idx as u32;
            if new_idx == self.items.len() {
                self.items
                    .resize((2 * new_idx).max(4), (0, [F128::ZERO; 128]));
            }
            self.items[new_idx] = (p, [F128::ZERO; 128]);
            &mut self.items[new_idx].1
        } else {
            &mut self.items[idx as usize].1
        }
    }

    #[inline]
    pub fn active_words(&self) -> &[(usize, [F128; 128])] {
        &self.items[..self.active_len]
    }
}

thread_local! {
    static TLS_TILE_SCRATCH: std::cell::RefCell<TileScratch> = std::cell::RefCell::new(TileScratch::new());
}

/// Borrow the thread-local reusable `TileScratch`, avoiding repeated multi-MiB macOS VM page faults.
pub fn with_tile_scratch<R>(circuit: &CircuitLayout, f: impl FnOnce(&mut TileScratch) -> R) -> R {
    TLS_TILE_SCRATCH.with(|cell| {
        let mut scratch = cell.borrow_mut();
        scratch.ensure_circuit(circuit);
        f(&mut scratch)
    })
}

/// Structured chip-local metadata (`whole64`, `lo32`, `d_pin0`), while active `F128` residual tiles
/// stay borrowed in place inside `TileScratch::active_words()` with zero `2 KiB` moves or sorts.
pub(super) struct StructuredLocalMeta {
    pub whole64_words: Vec<(usize, F128)>,
    pub lo32_words: Vec<(usize, F128)>,
    pub d_pin0: F128,
}

fn local_meta(chip: &ChipDef, scratch: &TileScratch, d_pin0: F128) -> StructuredLocalMeta {
    let whole64_words = scratch.w64_acc[..chip.used_words]
        .iter()
        .copied()
        .enumerate()
        .filter(|&(_, v)| v != F128::ZERO)
        .collect();
    let lo32_words = scratch.lo32_acc[..chip.used_words]
        .iter()
        .copied()
        .enumerate()
        .filter(|&(_, v)| v != F128::ZERO)
        .collect();

    StructuredLocalMeta {
        whole64_words,
        lo32_words,
        d_pin0,
    }
}

impl LaneContext {
    pub(super) fn transpose(
        &self,
        chip: &ChipDef,
        x_loc: &[F128],
        scratch: &mut TileScratch,
    ) -> StructuredLocalMeta {
        scratch.begin_chip(chip.used_words);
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
                            &mut scratch.w64_acc
                        } else {
                            &mut scratch.lo32_acc
                        };
                        weights[word] = weights[word].xor(scaled);
                    } else {
                        let tile = scratch.tile_mut(word / 2);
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
                    let slot = &mut scratch.tile_mut(q / 128)[q % 128];
                    *slot = slot.xor(xp.mul(apply_u64_byte_table(table, program.mask(t))));
                }
                for map in maps {
                    let word = map.word as usize;
                    let base = (word % 2) * 64;
                    let tile = scratch.tile_mut(word / 2);
                    for (slot, &mask) in tile[base..base + 64].iter_mut().zip(&map.masks) {
                        *slot = slot.xor(xp.mul(apply_u64_byte_table(table, mask)));
                    }
                }
                for t in parity {
                    let w = weight((t.address % 64) as usize);
                    let word = (t.address / 64) as usize;
                    let tile = scratch.tile_mut(word / 2);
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
        local_meta(chip, scratch, unit.reduce())
    }
}
