//! Forward evaluation of 64 binary linear forms at a time. A term reads
//! one witness word. Its mask selects either output lanes or input bits.
//! The same terms describe the transpose used by the large-kernel switch.
use std::collections::HashMap;

#[derive(Clone, Copy, Debug)]
pub(crate) struct Term {
    // Source word number in the high bits, rotation, source bit or lane in the low six.
    pub(crate) address: u32,
    mask: u32,
}

#[derive(Debug)]
struct Packet {
    ends: [u32; 3],
    unit: u32,
    dense_end: u32,
}

/// A dense 64 × 64 submatrix needs only one address. Each mask is
/// the image of the corresponding input bit, in increasing bit order.
#[derive(Debug)]
pub(crate) struct DenseWord {
    pub(crate) word: u32,
    pub(crate) masks: [u64; 64],
}

#[derive(Debug)]
pub struct ForwardSide {
    packets: Box<[Packet]>,
    terms: Box<[Term]>,
    masks: Box<[u64]>,
    dense: Box<[DenseWord]>,
}

/// Masks are interned once per compiled side. A folded multiply spreads every
/// input bit over the table index, unlike the identity of the low bits.
#[derive(Default)]
struct MaskHasher(u64);
impl std::hash::Hasher for MaskHasher {
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.write_u64(u64::from(b));
        }
    }
    fn write_u64(&mut self, x: u64) {
        let h = u128::from(self.0 ^ x) * 0x9e37_79b9_7f4a_7c15;
        self.0 = (h as u64) ^ ((h >> 64) as u64);
    }
    fn finish(&self) -> u64 {
        self.0
    }
}

#[derive(Default)]
struct Masks {
    index: HashMap<u64, u32, std::hash::BuildHasherDefault<MaskHasher>>,
    values: Vec<u64>,
}

impl Masks {
    fn intern(&mut self, mask: u64) -> u32 {
        *self.index.entry(mask).or_insert_with(|| {
            let id = u32::try_from(self.values.len()).expect("too many packet masks");
            self.values.push(mask);
            id
        })
    }
}

/// One matrix entry of a packet: the witness bit (pin - 1) above the six bits of its lane.
const LANE_BITS: u32 = 6;
const WORD_SHIFT: u32 = LANE_BITS + 6;

/// Groups a packet's entries by witness word, in increasing word order. Only the grouping
/// matters: each word's block is compiled from the set of its entries.
fn group_by_word(entries: &mut Vec<u64>, spare: &mut Vec<u64>, counts: &mut Vec<u32>) {
    if entries.is_sorted_by_key(|e| e >> WORD_SHIFT) {
        return;
    }
    let n = entries.len();
    let (lo, hi) = entries.iter().fold((u64::MAX, 0), |(lo, hi), &e| {
        (lo.min(e >> WORD_SHIFT), hi.max(e >> WORD_SHIFT))
    });
    let range = (hi - lo + 1) as usize;
    if range > 4 * n + 256 {
        entries.sort_unstable();
        return;
    }
    // A counting sort: linear in the entries and the span of words they touch.
    counts.clear();
    counts.resize(range + 1, 0);
    for &e in entries.iter() {
        counts[((e >> WORD_SHIFT) - lo) as usize + 1] += 1;
    }
    for i in 1..=range {
        counts[i] += counts[i - 1];
    }
    spare.clear();
    spare.resize(n, 0);
    for &e in entries.iter() {
        let slot = &mut counts[((e >> WORD_SHIFT) - lo) as usize];
        spare[*slot as usize] = e;
        *slot += 1;
    }
    std::mem::swap(entries, spare);
}

impl ForwardSide {
    pub(super) fn compile(offsets: &[u32], pins: &[u32]) -> (Self, bool) {
        let mut canonical = true;
        let mut packets = Vec::new();
        let mut terms = Vec::new();
        let mut dense = Vec::new();
        let mut masks = Masks::default();
        let mut entries = Vec::new();
        let (mut spare, mut word_counts) = (Vec::new(), Vec::new());
        let mut packet_terms: [Vec<Term>; 3] = Default::default();
        for start in (0..offsets.len() - 1).step_by(64) {
            if offsets[start] as usize == pins.len() {
                break;
            }
            let mut unit = 0;
            entries.clear();
            for (lane, bounds) in offsets[start..].windows(2).take(64).enumerate() {
                let form = &pins[bounds[0] as usize..bounds[1] as usize];
                canonical &= form.is_sorted_by(|a, b| a < b);
                for &pin in form {
                    if pin == 0 {
                        unit ^= 1 << lane;
                    } else {
                        entries.push(u64::from(pin - 1) << LANE_BITS | lane as u64);
                    }
                }
            }
            group_by_word(&mut entries, &mut spare, &mut word_counts);
            for block in entries.chunk_by(|a, b| a >> WORD_SHIFT == b >> WORD_SHIFT) {
                // Three descriptions of the same binary map. A diagonal is a
                // rotation, a column broadcasts one input bit, and a row takes
                // the parity of several input bits into one output lane.
                let mut active = [0u64; 3];
                for &entry in block {
                    let bit = (entry >> LANE_BITS) as u32 % 64;
                    let lane = entry as u32 % 64;
                    active[0] |= 1 << (lane.wrapping_sub(bit) % 64);
                    active[1] |= 1 << bit;
                    active[2] |= 1 << lane;
                }
                // Dense maps cost one field multiply per set bit when transposed
                // as rotations, versus one per source bit with a broadcast.
                // For lookup tables use the byte-table contraction even when
                // the rotation or parity representation has slightly fewer terms.
                let mode = if block.len() >= 4 * active[1].count_ones() as usize
                    && active[0].count_ones() > 8
                {
                    1
                } else {
                    // Break ties by the work of the transpose. A rotation
                    // visits each set bit, a broadcast reads the byte table,
                    // and a parity scales one weight then distributes it.
                    (0..3)
                        .min_by_key(|&i| {
                            let count = active[i].count_ones() as usize;
                            let cost = match i {
                                0 => 2 * block.len(),
                                1 => 5 * count,
                                _ => 2 * count + block.len(),
                            };
                            (count, cost)
                        })
                        .unwrap()
                };
                let mut weights = [0u64; 64];
                for &entry in block {
                    let bit = (entry >> LANE_BITS) as u32 % 64;
                    let lane = entry as u32 % 64;
                    let (index, selected) = match mode {
                        0 => (lane.wrapping_sub(bit) % 64, lane),
                        1 => (bit, lane),
                        _ => (lane, bit),
                    };
                    weights[index as usize] ^= 1 << selected;
                }
                if mode == 1 && active[1].count_ones() >= 48 {
                    dense.push(DenseWord {
                        word: (block[0] >> WORD_SHIFT) as u32,
                        masks: weights,
                    });
                    continue;
                }
                let mut indices = active[mode];
                while indices != 0 {
                    let i = indices.trailing_zeros();
                    indices &= indices - 1;
                    let weight = weights[i as usize];
                    if weight != 0 {
                        packet_terms[mode].push(Term {
                            address: ((block[0] >> LANE_BITS) as u32 & !63) | i,
                            mask: masks.intern(weight),
                        });
                    }
                }
            }
            let ends = packet_terms.each_mut().map(|group| {
                terms.append(group);
                u32::try_from(terms.len()).expect("too many packet terms")
            });
            packets.push(Packet {
                ends,
                unit: masks.intern(unit),
                dense_end: u32::try_from(dense.len()).expect("too many dense maps"),
            });
        }
        let program = Self {
            packets: packets.into_boxed_slice(),
            terms: terms.into_boxed_slice(),
            masks: masks.values.into_boxed_slice(),
            dense: dense.into_boxed_slice(),
        };
        (program, canonical)
    }

    /// The matrix this program evaluates, as row offsets and pins, for a matrix whose rows
    /// list distinct pins in increasing order. Pin zero is the unit; pin `p > 0` is witness
    /// bit `p - 1`. Rows past the last packet are empty.
    pub(super) fn restore(&self, num_rows: usize, num_pins: usize) -> (Vec<u32>, Vec<u32>) {
        let mut offsets = Vec::with_capacity(num_rows + 1);
        let mut pins = Vec::with_capacity(num_pins);
        offsets.push(0);
        let mut lanes: [Vec<u32>; 64] = std::array::from_fn(|_| Vec::new());
        for (unit, [rotate, broadcast, parity], dense) in self.packets() {
            for (lane, row) in lanes.iter_mut().enumerate() {
                row.clear();
                if unit >> lane & 1 == 1 {
                    row.push(0);
                }
            }
            let bits = |mut mask: u64| {
                std::iter::from_fn(move || {
                    (mask != 0).then(|| {
                        let i = mask.trailing_zeros();
                        mask &= mask - 1;
                        i
                    })
                })
            };
            for term in rotate {
                let (base, index) = (term.address & !63, term.address % 64);
                for lane in bits(self.mask(term)) {
                    lanes[lane as usize].push(base + (lane.wrapping_sub(index) % 64) + 1);
                }
            }
            for term in broadcast {
                for lane in bits(self.mask(term)) {
                    lanes[lane as usize].push(term.address + 1);
                }
            }
            for term in parity {
                let (base, lane) = (term.address & !63, term.address % 64);
                for bit in bits(self.mask(term)) {
                    lanes[lane as usize].push(base + bit + 1);
                }
            }
            for map in dense {
                for (bit, &mask) in map.masks.iter().enumerate() {
                    for lane in bits(mask) {
                        lanes[lane as usize].push(64 * map.word + bit as u32 + 1);
                    }
                }
            }
            for row in &mut lanes {
                row.sort_unstable();
                pins.extend_from_slice(row);
                offsets.push(pins.len() as u32);
            }
        }
        offsets.truncate(num_rows + 1);
        offsets.resize(num_rows + 1, pins.len() as u32);
        debug_assert_eq!(pins.len(), num_pins);
        (offsets, pins)
    }

    pub(crate) fn packets(&self) -> impl Iterator<Item = (u64, [&[Term]; 3], &[DenseWord])> {
        let mut start = 0;
        let mut dense = 0;
        self.packets.iter().map(move |p| {
            let [a, b, c] = p.ends.map(|x| x as usize);
            let parts = [&self.terms[start..a], &self.terms[a..b], &self.terms[b..c]];
            start = c;
            let maps = &self.dense[dense..p.dense_end as usize];
            dense = p.dense_end as usize;
            (self.masks[p.unit as usize], parts, maps)
        })
    }
    pub(crate) fn mask(&self, term: &Term) -> u64 {
        self.masks[term.mask as usize]
    }

    /// Write the live prefix; the tile reader clears all unused packet slots.
    pub fn emit(&self, words: &[u64], unit: u64, dst: &mut [u64]) {
        self.emit_lanes(words.as_chunks::<1>().0, unit, |i, [value]| dst[i] = value);
    }

    /// Evaluate the same chip definition for several frame invocations in
    /// lockstep. Each SIMD lane is an independent witness, while the rotations,
    /// masks, and instruction addresses are shared.
    pub fn emit_lanes<const N: usize>(
        &self,
        words: &[[u64; N]],
        unit: u64,
        mut write: impl FnMut(usize, [u64; N]),
    ) {
        for (i, (mask, [rotate, broadcast, parity], maps)) in self.packets().enumerate() {
            let mut acc = [mask & 0u64.wrapping_sub(unit & 1); N];
            for term in rotate {
                let word = words[(term.address >> 6) as usize];
                let mask = self.mask(term);
                for j in 0..N {
                    acc[j] ^= word[j].rotate_left(term.address & 63) & mask;
                }
            }
            for term in broadcast {
                let word = words[(term.address >> 6) as usize];
                let mask = self.mask(term);
                for j in 0..N {
                    let bit = (word[j] >> (term.address & 63)) & 1;
                    acc[j] ^= 0u64.wrapping_sub(bit) & mask;
                }
            }
            for term in parity {
                let word = words[(term.address >> 6) as usize];
                let mask = self.mask(term);
                for j in 0..N {
                    acc[j] ^= u64::from((word[j] & mask).count_ones() & 1) << (term.address & 63);
                }
            }
            for map in maps {
                let word = words[map.word as usize];
                for (bit, &mask) in map.masks.iter().enumerate() {
                    for j in 0..N {
                        acc[j] ^= 0u64.wrapping_sub((word[j] >> bit) & 1) & mask;
                    }
                }
            }
            write(i, acc);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::r1cs::circuit::CircuitLayout;

    fn compare(offsets: &[u32], pins: &[u32], words: &[u64], name: &str) {
        let (program, _) = ForwardSide::compile(offsets, pins);
        for unit in [0, 1] {
            let mut got = vec![0; (offsets.len() - 1).div_ceil(64)];
            program.emit(words, unit, &mut got);
            for (i, bounds) in offsets.windows(2).enumerate() {
                let mut bit = 0;
                for &pin in &pins[bounds[0] as usize..bounds[1] as usize] {
                    bit ^= if pin == 0 {
                        unit
                    } else {
                        let q = pin - 1;
                        (words[(q / 64) as usize] >> (q % 64)) & 1
                    };
                }
                assert_eq!((got[i / 64] >> (i % 64)) & 1, bit, "{name} equation {i}");
            }
        }
    }

    #[test]
    fn rotations_broadcasts_parities_and_cancellations() {
        let mut offsets = vec![0];
        let mut pins = Vec::new();
        for lane in 0..128 {
            if lane < 61 {
                pins.extend([0, 1 + (lane + 17) % 64, 65, 130, 130]);
                if lane == 60 {
                    pins.extend(129..190);
                    pins.push(0);
                }
            }
            offsets.push(pins.len() as u32);
        }
        compare(
            &offsets,
            &pins,
            &[0x2729_ac25_ff00_222a, 1, u64::MAX],
            "mixed",
        );
        compare(&[0; 65], &[], &[], "empty");
    }

    #[test]
    fn exported_programs_match_original_pins() {
        let circuit = CircuitLayout::load_kernel(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/tests/fixtures/product.iwk"
        ))
        .unwrap();
        let mut seed = 0xda942042e4dd58b5u64;
        for chip in &circuit.defs {
            let words: Vec<_> = (0..chip.used_words)
                .map(|_| {
                    seed ^= seed << 13;
                    seed ^= seed >> 7;
                    seed ^= seed << 17;
                    seed
                })
                .collect();
            for side in [&chip.local_a, &chip.local_b, &chip.local_c] {
                compare(&side.offsets, &side.columns, &words, &chip.name);
            }
        }
    }
}
