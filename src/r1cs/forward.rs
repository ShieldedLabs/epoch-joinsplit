//! Forward evaluation of 64 binary linear forms at a time. A term reads
//! one witness word. Its mask selects either output lanes or input bits.
//! The same terms describe the transpose used by the large-kernel switch.
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, serde::Serialize, serde::Deserialize)]
pub(crate) struct Term {
    // Source word number in the high bits, rotation, source bit or lane in the low six.
    pub(crate) address: u32,
    mask: u32,
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
struct Packet {
    ends: [u32; 3],
    unit: u32,
    dense_end: u32,
}

/// A dense 64 × 64 submatrix needs only one address. Each mask is
/// the image of the corresponding input bit, in increasing bit order.
#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub(crate) struct DenseWord {
    pub(crate) word: u32,
    #[serde(with = "columns")]
    pub(crate) masks: [u64; 64],
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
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

fn bits(mut mask: u64) -> impl Iterator<Item = u32> {
    std::iter::from_fn(move || {
        (mask != 0).then(|| {
            let i = mask.trailing_zeros();
            mask &= mask - 1;
            i
        })
    })
}

impl ForwardSide {
    pub(super) fn compile(offsets: &[u32], pins: &[u32]) -> (Self, bool) {
        let mut canonical = true;
        let mut packets = Vec::new();
        let mut terms = Vec::new();
        let mut dense = Vec::new();
        let mut masks = Masks::default();
        let mut runs = Vec::new();
        let mut packet_terms: [Vec<Term>; 3] = Default::default();
        for start in (0..offsets.len() - 1).step_by(64) {
            if offsets[start] as usize == pins.len() {
                break;
            }
            let mut unit = 0;
            runs.clear();
            for (lane, bounds) in offsets[start..].windows(2).take(64).enumerate() {
                let form = &pins[bounds[0] as usize..bounds[1] as usize];
                // Group pins by input word. XOR cancels repeated pins, but
                // only strictly ordered inputs can be restored from the masks.
                canonical &= form.is_sorted_by(|a, b| a < b);
                for run in form.chunk_by(|a, b| a.div_ceil(64) == b.div_ceil(64)) {
                    if run[0] == 0 {
                        unit ^= (run.len() as u64 & 1) << lane;
                    } else {
                        let bits = run
                            .iter()
                            .fold(0u64, |mask, &p| mask ^ (1 << ((p - 1) % 64)));
                        runs.push(((run[0] - 1) / 64, lane as u32, bits));
                    }
                }
            }
            runs.sort_unstable_by_key(|r| r.0);
            for block in runs.chunk_by(|a, b| a.0 == b.0) {
                let word = block[0].0;
                let mut pin_count = 0;
                // Count the rotations, broadcasts and output lanes touched by this word.
                let mut active = [0u64; 3];
                for &(_, lane, bits) in block {
                    // Bit b contributes to rotation (lane - b) mod 64.
                    active[0] |= bits.reverse_bits().rotate_left(lane + 1);
                    active[1] |= bits;
                    active[2] |= 1 << lane;
                    pin_count += bits.count_ones() as usize;
                }
                // Dense maps cost one field multiply per set bit when transposed
                // as rotations, versus one per source bit with a broadcast.
                // For lookup tables use the byte-table contraction even when
                // the rotation or parity representation has slightly fewer terms.
                let mode = if pin_count >= 4 * active[1].count_ones() as usize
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
                                0 => 2 * pin_count,
                                1 => 5 * count,
                                _ => 2 * count + pin_count,
                            };
                            (count, cost)
                        })
                        .unwrap()
                };
                let mut weights = [0u64; 64];
                for &(_, lane, mut bits) in block {
                    if mode == 2 {
                        weights[lane as usize] ^= bits;
                        continue;
                    }
                    if mode == 0 {
                        bits = bits.reverse_bits().rotate_left(lane + 1);
                    }
                    while bits != 0 {
                        weights[bits.trailing_zeros() as usize] ^= 1 << lane;
                        bits &= bits - 1;
                    }
                }
                if mode == 1 && active[1].count_ones() >= 48 {
                    dense.push(DenseWord {
                        word,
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
                            address: word * 64 + i,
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

    /// Visit input columns as masks of output lanes. Rotations and parities
    /// can contribute several disjoint masks for the same pin.
    fn columns(&self, packet: (u64, [&[Term]; 3], &[DenseWord]), mut visit: impl FnMut(u32, u64)) {
        let (unit, [rotate, broadcast, parity], dense) = packet;
        visit(0, unit);
        for term in rotate {
            let (base, shift) = (term.address & !63, term.address % 64);
            for lane in bits(self.mask(term)) {
                visit(base + (lane.wrapping_sub(shift) % 64) + 1, 1 << lane);
            }
        }
        for term in broadcast {
            visit(term.address + 1, self.mask(term));
        }
        for term in parity {
            for bit in bits(self.mask(term)) {
                visit((term.address & !63) + bit + 1, 1 << (term.address % 64));
            }
        }
        for map in dense {
            for (bit, &mask) in map.masks.iter().enumerate() {
                visit(64 * map.word + bit as u32 + 1, mask);
            }
        }
    }

    /// Materializing a table constrains each result bit to its XOR form.
    /// Extract the input part of those columns directly from B, in the
    /// three-word layout used by the witness writer.
    pub(super) fn lookup(
        &self,
        first: usize,
        table: &super::circuit::FastAffineTable,
    ) -> Vec<[u64; 3]> {
        let mut masks = vec![[0; 3]; (table.max_word + 1 - table.min_word) * 64];
        let end = first + table.out_bits;
        for (i, packet) in self
            .packets()
            .enumerate()
            .take(end.div_ceil(64))
            .skip(first / 64)
        {
            let from = first.saturating_sub(64 * i);
            let to = (end - 64 * i).min(64);
            let shift = 64 * i + from - first;
            self.columns(packet, |pin, mask| {
                if pin == 0 || pin >= table.out_pin {
                    return;
                }
                let bit = (pin - 1) as usize;
                if bit / 64 < table.min_word || bit / 64 > table.max_word {
                    return;
                }
                let dst = &mut masks[bit - 64 * table.min_word];
                let part = u128::from((mask & (u64::MAX >> (64 - to))) >> from) << (shift % 64);
                dst[shift / 64] ^= part as u64;
                if shift / 64 < 2 {
                    dst[shift / 64 + 1] ^= (part >> 64) as u64;
                }
            });
        }
        masks
    }

    /// Recover a canonical side with pins in strictly increasing order.
    pub(super) fn restore(&self, num_rows: usize, num_pins: usize) -> (Vec<u32>, Vec<u32>) {
        let mut offsets = Vec::with_capacity(num_rows + 1);
        let mut pins = Vec::with_capacity(num_pins);
        offsets.push(0);
        let mut lanes: [Vec<u32>; 64] = std::array::from_fn(|_| Vec::new());
        for packet in self.packets() {
            self.columns(packet, |pin, mask| {
                for lane in bits(mask) {
                    lanes[lane as usize].push(pin);
                }
            });
            for row in &mut lanes {
                row.sort_unstable();
                pins.append(row);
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
    fn word_boundaries_and_repeated_runs() {
        let pins = [0, 1, 64, 65, 128, 129];
        let (program, canonical) = ForwardSide::compile(&[0, 6], &pins);
        assert!(canonical);
        assert_eq!(program.restore(1, pins.len()), (vec![0, 6], pins.to_vec()));

        // Revisit word zero after word one. Duplicates cancel both within
        // and across runs, including repeated occurrences of the unit.
        let offsets = [0, 8, 14];
        let pins = [0, 0, 1, 64, 65, 1, 0, 129, 128, 128, 64, 0, 65, 0];
        assert!(!ForwardSide::compile(&offsets, &pins).1);
        for bit in [0, 63, 64, 127, 128] {
            let mut words = [0; 3];
            words[bit / 64] = 1 << (bit % 64);
            compare(&offsets, &pins, &words, "repeated runs");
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
                let (offsets, pins) = side.decode();
                compare(&offsets, &pins, &words, &chip.name);
            }
        }
    }
}

mod columns {
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    pub fn serialize<S: Serializer>(x: &[u64; 64], s: S) -> Result<S::Ok, S::Error> {
        let parts: &[[u64; 32]; 2] = x.as_chunks::<32>().0.try_into().unwrap();
        parts.serialize(s)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<[u64; 64], D::Error> {
        let x = <[[u64; 32]; 2]>::deserialize(d)?;
        x.as_flattened()
            .try_into()
            .map_err(serde::de::Error::custom)
    }
}
