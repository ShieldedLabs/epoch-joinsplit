//! Local constraint matrices. Compile repeated packet shapes into word
//! operations and evaluate the residual coefficients by parity.

#[derive(Clone, Debug)]
pub struct Csr {
    pub offsets: Vec<u32>,
    pub columns: Vec<u32>,
    /// Non-empty row indices `(eq_idx, start, end)` into `columns`.
    pub nonempty_rows: Vec<(u32, u32, u32)>,
    /// Word-packed parity rows `(eq_idx_with_unit_flag, wm_start, wm_end)` into `word_masks`
    /// (`eq_idx_with_unit_flag` bit 31 = includes `pin 0`), turning 110-pin table rows into 4 `POPCNT`s!
    pub packed_rows: Vec<(u32, u32, u32)>,
    pub word_masks: Vec<(u32, u64)>,
}

fn pack_rows_to_word_masks(
    rows: &[(u32, u32, u32)],
    columns: &[u32],
) -> (Vec<(u32, u32, u32)>, Vec<(u32, u64)>) {
    let mut packed_rows = Vec::with_capacity(rows.len());
    let mut word_masks: Vec<(u32, u64)> = Vec::new();
    for &(eq, s, e) in rows {
        let wm_start = word_masks.len() as u32;
        let mut has_unit = false;
        let mut cur_w = u32::MAX;
        let mut cur_m = 0u64;
        for &pin in &columns[s as usize..e as usize] {
            if pin == 0 {
                has_unit = !has_unit;
            } else {
                let q = (pin - 1) as usize;
                let w = (q >> 6) as u32;
                let bit = 1u64 << (q & 63);
                if w == cur_w {
                    cur_m ^= bit;
                } else {
                    if cur_m != 0 {
                        word_masks.push((cur_w, cur_m));
                    }
                    cur_w = w;
                    cur_m = bit;
                }
            }
        }
        if cur_m != 0 {
            word_masks.push((cur_w, cur_m));
        }
        let wm_end = word_masks.len() as u32;
        let eq_flagged = eq | (if has_unit { 1u32 << 31 } else { 0 });
        packed_rows.push((eq_flagged, wm_start, wm_end));
    }
    (packed_rows, word_masks)
}

impl Csr {
    pub fn from_raw(offsets: Vec<u32>, columns: Vec<u32>) -> Self {
        let num_rows = offsets.len().saturating_sub(1);
        let mut nonempty_rows = Vec::new();
        for eq in 0..num_rows {
            let s = offsets[eq];
            let e = offsets[eq + 1];
            if s < e {
                nonempty_rows.push((eq as u32, s, e));
            }
        }
        let (packed_rows, word_masks) = pack_rows_to_word_masks(&nonempty_rows, &columns);
        Self {
            offsets,
            columns,
            nonempty_rows,
            packed_rows,
            word_masks,
        }
    }

    #[inline]
    pub fn pins(&self, eq_idx: usize) -> &[u32] {
        let start = self.offsets[eq_idx] as usize;
        let end = self.offsets[eq_idx + 1] as usize;
        &self.columns[start..end]
    }
}

/// Dense table packet (`<= 256` distinct pins across `64` lanes of one packet `pkt`):
/// stores `(q, lane_mask64)` per active pin (`q = pin - 1`), evaluated via a shared `8 × 256`
/// byte-lookup table on `lane_weights[0..64]` (`~3 ns`/pin instead of `~110` bit-CSR reads).
#[derive(Clone, Debug)]
pub struct DensePinBlock {
    pub pkt: u32,
    pub pins: Vec<(u32, u64)>,
}

/// Terms from one witness word with the same source-to-lane rotation can
/// be evaluated together, including runs crossing a packet boundary.
#[derive(Clone, Debug)]
struct Rotation {
    word: u32,
    shift: u32,
    lanes: u64,
}

#[derive(Clone, Debug)]
struct PacketRotations {
    // Only packets with residual equations have an entry.
    packets: Vec<(usize, u64, std::ops::Range<usize>)>,
    terms: Vec<Rotation>,
}

impl PacketRotations {
    fn compile(rows: &[(u32, u32, u32)], pins: &[u32]) -> Option<Self> {
        if rows.len() < 256 {
            return None;
        }
        let mut packets = Vec::new();
        let mut terms = Vec::new();
        for group in rows.chunk_by(|a, b| a.0 / 64 == b.0 / 64) {
            let mut rotations = std::collections::BTreeMap::new();
            let mut units = 0;
            for &(eq, start, end) in group {
                let lane = eq % 64;
                for &pin in &pins[start as usize..end as usize] {
                    if pin == 0 {
                        units ^= 1 << lane;
                    } else {
                        let bit = pin - 1;
                        let shift = lane.wrapping_sub(bit) % 64;
                        *rotations.entry((bit / 64, shift)).or_insert(0u64) ^= 1 << lane;
                    }
                }
            }
            let start = terms.len();
            terms.extend(
                rotations
                    .into_iter()
                    .map(|((word, shift), lanes)| Rotation { word, shift, lanes }),
            );
            // Keep scalar parity evaluation for unstructured matrices.
            if terms.len() > rows.len() / 2 {
                return None;
            }
            packets.push(((group[0].0 / 64) as usize, units, start..terms.len()));
        }
        Some(Self { packets, terms })
    }

    fn eval(&self, witness: &[u64], unit: u64, base: usize, out: &mut [u64]) {
        for (packet, units, range) in &self.packets {
            let mut acc = units & 0u64.wrapping_sub(unit & 1);
            for term in &self.terms[range.clone()] {
                acc ^= witness[base + term.word as usize].rotate_left(term.shift) & term.lanes;
            }
            out[*packet] ^= acc;
        }
    }
}

/// Lossless intra-chip structural decomposition of one `Csr` (`M = whole64 + lo32 + bcast64 + bcast32 + dense + residual`).
#[derive(Clone, Debug)]
pub struct StructuredSide {
    packet_rotations: Option<PacketRotations>,
    /// `(pkt, local_u64_word)` where `pin = 1 + 64*lw + k` appears at lane `k` for all `k = 0..63` (`I_64`).
    pub whole64: Vec<(u32, u32)>,
    /// `(pkt, local_u64_word)` where `pin = 1 + 64*lw + k` appears at lane `k` for `k = 0..31` (`I_32`).
    pub lo32: Vec<(u32, u32)>,
    /// `(pkt, pin)` where `pin` (`0` = unit or `q + 1`) appears across all `64` lanes `0..63`.
    pub bcast64: Vec<(u32, u32)>,
    /// `(pkt, pin)` where `pin` appears across all `32` low lanes `0..31`.
    pub bcast32: Vec<(u32, u32)>,
    /// Dense table packets.
    pub dense_blocks: Vec<DensePinBlock>,
    /// Remaining irregular scalar entries `(eq_idx, start, end)` into `residual_cols`.
    pub residual_rows: Vec<(u32, u32, u32)>,
    pub residual_cols: Vec<u32>,
    /// Word-packed parity masks for `residual_rows` (`POPCNT` fast path in `eval_structured_side_packets`).
    pub res_packed_rows: Vec<(u32, u32, u32)>,
    pub res_word_masks: Vec<(u32, u64)>,
}

impl StructuredSide {
    pub fn extract(csr: &Csr, num_packets: usize) -> Self {
        Self::from_pins(&csr.offsets, &csr.columns, num_packets)
    }

    pub(in crate::r1cs) fn from_pins(offsets: &[u32], columns: &[u32], num_packets: usize) -> Self {
        let mut whole64 = Vec::new();
        let mut lo32 = Vec::new();
        let mut bcast64 = Vec::new();
        let mut bcast32 = Vec::new();
        let mut dense_blocks = Vec::new();
        let mut residual_rows = Vec::new();
        let mut residual_cols = Vec::new();

        for pkt in 0..num_packets {
            let base_eq = 64 * pkt;
            let any_nonempty = offsets[base_eq] < offsets[base_eq + 64];
            if !any_nonempty {
                continue;
            }
            let mut lanes: [Vec<u32>; 64] = std::array::from_fn(|k| {
                columns[offsets[base_eq + k] as usize..offsets[base_eq + k + 1] as usize].to_vec()
            });

            // 1. Whole 64-bit word identities (`I_64`):
            let cand64: Vec<u32> = lanes[0]
                .iter()
                .copied()
                .filter(|&p| p > 0 && ((p - 1) & 63) == 0)
                .collect();
            for p0 in cand64 {
                if (0..64u32).all(|k| lanes[k as usize].binary_search(&(p0 + k)).is_ok()) {
                    for k in 0..64u32 {
                        let idx = lanes[k as usize].binary_search(&(p0 + k)).unwrap();
                        lanes[k as usize].remove(idx);
                    }
                    whole64.push((pkt as u32, (p0 - 1) >> 6));
                }
            }

            // 2. Low 32-bit half-word identities (`I_32`, e.g. a 160-bit tail):
            let cand32: Vec<u32> = lanes[0]
                .iter()
                .copied()
                .filter(|&p| p > 0 && ((p - 1) & 63) == 0)
                .collect();
            for p0 in cand32 {
                if (0..32u32).all(|k| lanes[k as usize].binary_search(&(p0 + k)).is_ok()) {
                    for k in 0..32u32 {
                        let idx = lanes[k as usize].binary_search(&(p0 + k)).unwrap();
                        lanes[k as usize].remove(idx);
                    }
                    lo32.push((pkt as u32, (p0 - 1) >> 6));
                }
            }

            // 3. 64-lane broadcasts (`pin 0` in `materialize`, `dir` in 64-bit `swap`):
            let b64_cand = lanes[0].clone();
            for pin in b64_cand {
                if (0..64usize).all(|k| lanes[k].binary_search(&pin).is_ok()) {
                    for lane in &mut lanes {
                        let idx = lane.binary_search(&pin).unwrap();
                        lane.remove(idx);
                    }
                    bcast64.push((pkt as u32, pin));
                }
            }

            // 4. Low 32-lane broadcasts (`pin 0` / `dir` on `160`-bit `32`-lane tail packets):
            let b32_cand = lanes[0].clone();
            for pin in b32_cand {
                if (0..32usize).all(|k| lanes[k].binary_search(&pin).is_ok()) {
                    for lane in &mut lanes[0..32] {
                        let idx = lane.binary_search(&pin).unwrap();
                        lane.remove(idx);
                    }
                    bcast32.push((pkt as u32, pin));
                }
            }

            // 5. Dense table/sum packets (`<= 256` distinct pins, or any packet with >= 3x pin reuse):
            let rem_nnz: usize = lanes
                .iter()
                .map(|v| v.iter().filter(|&&p| p > 0).count())
                .sum();
            if rem_nnz >= 256 {
                let mut pairs: Vec<(u32, u64)> = Vec::with_capacity(rem_nnz);
                for (k, lane) in lanes.iter().enumerate() {
                    let bit = 1u64 << k;
                    for &p in lane {
                        if p > 0 {
                            pairs.push((p, bit));
                        }
                    }
                }
                pairs.sort_unstable_by_key(|&(p, _)| p);
                let mut coalesced: Vec<(u32, u64)> = Vec::with_capacity(pairs.len() / 2 + 1);
                for (p, bit) in pairs {
                    if let Some(last) = coalesced.last_mut()
                        && last.0 == p
                    {
                        last.1 |= bit;
                    } else {
                        coalesced.push((p, bit));
                    }
                }
                let distinct_len = coalesced.len();
                if distinct_len > 0 && (distinct_len <= 256 || rem_nnz >= 3 * distinct_len) {
                    for lane in &mut lanes {
                        lane.retain(|&p| p == 0);
                    }
                    let pins = coalesced.into_iter().map(|(p, m)| (p - 1, m)).collect();
                    dense_blocks.push(DensePinBlock {
                        pkt: pkt as u32,
                        pins,
                    });
                }
            }

            // 6. Remaining irregular residual pins:
            for (k, lane) in lanes.into_iter().enumerate() {
                if !lane.is_empty() {
                    let s = residual_cols.len() as u32;
                    residual_cols.extend_from_slice(&lane);
                    let e = residual_cols.len() as u32;
                    residual_rows.push(((base_eq + k) as u32, s, e));
                }
            }
        }

        let packet_rotations = PacketRotations::compile(&residual_rows, &residual_cols);
        let (res_packed_rows, res_word_masks) = if packet_rotations.is_none() {
            pack_rows_to_word_masks(&residual_rows, &residual_cols)
        } else {
            (Vec::new(), Vec::new())
        };
        Self {
            packet_rotations,
            whole64,
            lo32,
            bcast64,
            bcast32,
            dense_blocks,
            residual_rows,
            residual_cols,
            res_packed_rows,
            res_word_masks,
        }
    }
}

#[derive(Clone, Debug)]
pub struct StructuredBody {
    pub a: StructuredSide,
    pub b: StructuredSide,
    pub c: StructuredSide,
}

#[inline]
fn eval_packed_rows(
    packed_rows: &[(u32, u32, u32)],
    wms: &[(u32, u64)],
    witness: &[u64],
    unit: u64,
    w_base: usize,
    out: &mut [u64],
) {
    let unit_b = (unit & 1) as u32;
    for &(eq_flag, s, e) in packed_rows {
        let mut parity = if (eq_flag >> 31) != 0 { unit_b } else { 0 };
        for &(lw, mask) in &wms[s as usize..e as usize] {
            parity ^= (witness[w_base + lw as usize] & mask).count_ones();
        }
        if (parity & 1) != 0 {
            let eq = eq_flag & 0x7FFF_FFFF;
            out[(eq >> 6) as usize] ^= 1u64 << (eq & 63);
        }
    }
}

#[inline]
pub fn eval_chip_csr_packets(
    csr: &Csr,
    witness: &[u64],
    unit: u64,
    w_base: usize,
    out: &mut [u64],
) {
    eval_packed_rows(
        &csr.packed_rows,
        &csr.word_masks,
        witness,
        unit,
        w_base,
        out,
    );
}

/// Word-parallel `u64` packet evaluator exploiting `StructuredSide` (`whole64`, `lo32`, `bcast64`,
/// `bcast32`, branchless word-cached `dense_blocks`, and `POPCNT` on `res_packed_rows`).
#[inline]
pub fn eval_structured_side_packets(
    st: &StructuredSide,
    witness: &[u64],
    unit: u64,
    w_base: usize,
    out: &mut [u64],
) {
    let unit_b = unit & 1;
    for &(pkt, lw) in &st.whole64 {
        out[pkt as usize] ^= witness[w_base + lw as usize];
    }
    for &(pkt, lw) in &st.lo32 {
        out[pkt as usize] ^= witness[w_base + lw as usize] & 0xFFFF_FFFF;
    }
    for &(pkt, pin) in &st.bcast64 {
        let bit = if pin == 0 {
            unit_b
        } else {
            let q = (pin - 1) as usize;
            (witness[w_base + (q >> 6)] >> (q & 63)) & 1
        };
        out[pkt as usize] ^= 0u64.wrapping_sub(bit);
    }
    for &(pkt, pin) in &st.bcast32 {
        let bit = if pin == 0 {
            unit_b
        } else {
            let q = (pin - 1) as usize;
            (witness[w_base + (q >> 6)] >> (q & 63)) & 1
        };
        out[pkt as usize] ^= 0u64.wrapping_sub(bit) & 0xFFFF_FFFF;
    }
    for blk in &st.dense_blocks {
        let mut cur_w_idx = usize::MAX;
        let mut cur_w_val = 0u64;
        let mut pkt_acc = 0u64;
        for &(q, lane_mask) in &blk.pins {
            let w_idx = (q >> 6) as usize;
            if w_idx != cur_w_idx {
                cur_w_idx = w_idx;
                cur_w_val = witness[w_base + w_idx];
            }
            let bit = (cur_w_val >> (q & 63)) & 1;
            pkt_acc ^= lane_mask & 0u64.wrapping_sub(bit);
        }
        out[blk.pkt as usize] ^= pkt_acc;
    }
    if let Some(plan) = &st.packet_rotations {
        plan.eval(witness, unit, w_base, out);
        return;
    }
    eval_packed_rows(
        &st.res_packed_rows,
        &st.res_word_masks,
        witness,
        unit,
        w_base,
        out,
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rotated_packets_match_scalar_parity_with_constants_and_repeated_pins() {
        let mut offsets = vec![0];
        let mut pins = Vec::new();
        for eq in 0..317 {
            let pin = (eq + 29) % 128 + 1;
            pins.extend([pin, (eq + 5) % 64 + 129]);
            if eq % 7 == 0 {
                pins.extend([0, pin]);
            }
            offsets.push(pins.len() as u32);
        }
        let csr = Csr::from_raw(offsets, pins);
        let plan = PacketRotations::compile(&csr.nonempty_rows, &csr.columns).unwrap();
        let witness = [
            0,
            0x3810_ac5f_0216_2017,
            0xf142_132d_8b00_7cfa,
            0x351a_8583_f872_af10,
        ];
        for unit in [0, 1] {
            let mut got = [0; 5];
            let mut want = [0; 5];
            plan.eval(&witness, unit, 1, &mut got);
            eval_chip_csr_packets(&csr, &witness, unit, 1, &mut want);
            assert_eq!(got, want);
        }
    }
}
