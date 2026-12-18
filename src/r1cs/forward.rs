//! Forward evaluation of 64 binary linear forms at a time. A term reads
//! one witness word. Its mask selects either output lanes or input bits.
//! The same terms describe the transpose used by the large-kernel switch.
use std::collections::HashMap;

// Pack an 18-bit address and a local mask index into one word. Larger
// circuits can always use the escape followed by two full-width operands.
const ADDRESS_BITS: u32 = 18;
const MASK_LIMIT: u32 = 1 << (32 - ADDRESS_BITS);

pub(crate) struct Terms<'a> {
    codes: &'a [u32],
    masks: &'a [u64],
}

impl Iterator for Terms<'_> {
    type Item = (u32, u64);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        let code = *self.codes.split_off_first()?;
        let (address, mask) = if code == u32::MAX {
            let (&[address, mask], rest) = self.codes.split_first_chunk().unwrap();
            self.codes = rest;
            (address, mask)
        } else {
            (code & ((1 << ADDRESS_BITS) - 1), code >> ADDRESS_BITS)
        };
        Some((address, self.masks[mask as usize]))
    }
}

type PacketView<'a> = (u64, [Terms<'a>; 3], &'a [DenseWord]);

#[derive(Debug, serde::Serialize, serde::Deserialize)]
struct Packet {
    ends: [u32; 3],
    unit: u32,
    mask_start: u32,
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
    terms: Box<[u32]>,
    masks: Box<[u64]>,
    dense: Box<[DenseWord]>,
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
        let mut masks = Vec::new();
        let mut index = HashMap::new();
        let mut mask_start = 0;
        let mut runs = Vec::new();
        let mut packet_terms: [Vec<u32>; 3] = Default::default();
        for start in (0..offsets.len() - 1).step_by(64) {
            if offsets[start] as usize == pins.len() {
                break;
            }
            // Start a new dictionary between packets, leaving space for
            // masks introduced by the next packet.
            if index.len() >= (MASK_LIMIT * 3 / 4) as usize {
                index.clear();
                mask_start = u32::try_from(masks.len()).expect("too many masks");
            }
            let mut intern = |mask| {
                *index.entry(mask).or_insert_with(|| {
                    let id = u32::try_from(masks.len()).expect("too many masks") - mask_start;
                    masks.push(mask);
                    id
                })
            };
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
                    let counts = active.map(|mask| mask.count_ones() as usize);
                    let costs = [2 * pin_count, 5 * counts[1], 2 * counts[2] + pin_count];
                    (0..3).min_by_key(|&i| (counts[i], costs[i])).unwrap()
                };
                let mut weights = [0u64; 64];
                for &(_, lane, inputs) in block {
                    if mode == 2 {
                        weights[lane as usize] ^= inputs;
                        continue;
                    }
                    let indices = if mode == 0 {
                        inputs.reverse_bits().rotate_left(lane + 1)
                    } else {
                        inputs
                    };
                    for i in bits(indices) {
                        weights[i as usize] ^= 1 << lane;
                    }
                }
                if mode == 1 && active[1].count_ones() >= 48 {
                    dense.push(DenseWord {
                        word,
                        masks: weights,
                    });
                    continue;
                }
                for i in bits(active[mode]) {
                    let weight = weights[i as usize];
                    if weight != 0 {
                        // The low six address bits select a rotation, input bit or lane.
                        let address = word * 64 + i;
                        let mask = intern(weight);
                        let group = &mut packet_terms[mode];
                        if address < 1 << ADDRESS_BITS && mask < MASK_LIMIT - 1 {
                            group.push(address | (mask << ADDRESS_BITS));
                        } else {
                            group.extend([u32::MAX, address, mask]);
                        }
                    }
                }
            }
            let ends = packet_terms.each_mut().map(|group| {
                terms.append(group);
                u32::try_from(terms.len()).expect("too many packet terms")
            });
            packets.push(Packet {
                ends,
                unit: intern(unit),
                mask_start,
                dense_end: u32::try_from(dense.len()).expect("too many dense maps"),
            });
        }
        let program = Self {
            packets: packets.into_boxed_slice(),
            terms: terms.into_boxed_slice(),
            masks: masks.into_boxed_slice(),
            dense: dense.into_boxed_slice(),
        };
        (program, canonical)
    }

    /// Visit input columns as masks of output lanes. Rotations and parities
    /// can contribute several disjoint masks for the same pin.
    fn columns(packet: PacketView<'_>, mut visit: impl FnMut(u32, u64)) {
        let (unit, [rotate, broadcast, parity], dense) = packet;
        visit(0, unit);
        for (address, mask) in rotate {
            let (base, shift) = (address & !63, address % 64);
            for lane in bits(mask) {
                visit(base + (lane.wrapping_sub(shift) % 64) + 1, 1 << lane);
            }
        }
        for (address, mask) in broadcast {
            visit(address + 1, mask);
        }
        for (address, mask) in parity {
            for bit in bits(mask) {
                visit((address & !63) + bit + 1, 1 << (address % 64));
            }
        }
        for map in dense {
            for (bit, &mask) in map.masks.iter().enumerate() {
                visit(64 * map.word + bit as u32 + 1, mask);
            }
        }
    }

    /// Recover a canonical side with pins in strictly increasing order.
    pub(super) fn restore(&self, num_rows: usize, num_pins: usize) -> (Vec<u32>, Vec<u32>) {
        let mut offsets = Vec::with_capacity(num_rows + 1);
        let mut pins = Vec::with_capacity(num_pins);
        offsets.push(0);
        let mut lanes: [Vec<u32>; 64] = std::array::from_fn(|_| Vec::new());
        for packet in self.packets() {
            Self::columns(packet, |pin, mask| {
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

    pub(crate) fn packets(&self) -> impl Iterator<Item = PacketView<'_>> {
        self.packets_from(0)
    }

    fn packets_from(&self, first: usize) -> impl Iterator<Item = PacketView<'_>> {
        let (mut start, mut dense) = if first == 0 {
            (0, 0)
        } else {
            let prev = &self.packets[first - 1];
            (prev.ends[2] as usize, prev.dense_end as usize)
        };
        self.packets[first..].iter().map(move |p| {
            let [a, b, c] = p.ends.map(|x| x as usize);
            let parts = [&self.terms[start..a], &self.terms[a..b], &self.terms[b..c]];
            start = c;
            let maps = &self.dense[dense..p.dense_end as usize];
            dense = p.dense_end as usize;
            let masks = &self.masks[p.mask_start as usize..];
            (
                masks[p.unit as usize],
                parts.map(|codes| Terms { codes, masks }),
                maps,
            )
        })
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
        for (i, packet) in self.packets().enumerate() {
            write(i, Self::evaluate::<N, false>(packet, words, unit));
        }
    }

    pub(super) fn lookup_packet(&self, index: usize, words: &[u64], unit: u64) -> u64 {
        Self::evaluate::<1, true>(
            self.packets_from(index).next().unwrap(),
            words.as_chunks::<1>().0,
            unit,
        )[0]
    }

    #[inline]
    fn evaluate<const N: usize, const SPARSE: bool>(
        (mask, [rotate, broadcast, parity], maps): PacketView<'_>,
        words: &[[u64; N]],
        unit: u64,
    ) -> [u64; N] {
        let mut acc = [mask & 0u64.wrapping_sub(unit & 1); N];
        for (address, mask) in rotate {
            let word = words[(address >> 6) as usize];
            for j in 0..N {
                acc[j] ^= word[j].rotate_left(address & 63) & mask;
            }
        }
        for (address, mask) in broadcast {
            let word = words[(address >> 6) as usize];
            for j in 0..N {
                let bit = (word[j] >> (address & 63)) & 1;
                acc[j] ^= 0u64.wrapping_sub(bit) & mask;
            }
        }
        for (address, mask) in parity {
            let word = words[(address >> 6) as usize];
            for j in 0..N {
                acc[j] ^= u64::from((word[j] & mask).count_ones() & 1) << (address & 63);
            }
        }
        for map in maps {
            let word = words[map.word as usize];
            if SPARSE {
                for j in 0..N {
                    for bit in bits(word[j]) {
                        acc[j] ^= map.masks[bit as usize];
                    }
                }
                continue;
            }
            for (bit, &mask) in map.masks.iter().enumerate() {
                for j in 0..N {
                    acc[j] ^= 0u64.wrapping_sub((word[j] >> bit) & 1) & mask;
                }
            }
        }
        acc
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
            for (i, &value) in got[..program.packets.len()].iter().enumerate() {
                assert_eq!(
                    program.lookup_packet(i, words, unit),
                    value,
                    "{name} packet {i}"
                );
            }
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
    fn oversized_packet_and_dictionary_restart() {
        // Five parity masks per word exhaust the dictionary within a
        // packet. The last word also needs an extended source address.
        let words = (1 << (ADDRESS_BITS - 6)) + 1;
        let mut offsets = vec![0];
        let mut pins = Vec::new();
        for lane in 0..5 {
            for word in 0..words {
                let mask = ((0xff << 48) | u64::from(5 * word + lane)).rotate_left(10 * lane);
                pins.extend(bits(mask).map(|bit| 64 * word + bit + 1));
            }
            offsets.push(pins.len() as u32);
        }
        offsets.resize(65, pins.len() as u32);
        pins.extend([0, 2, 64]);
        offsets.push(pins.len() as u32);
        let (program, canonical) = ForwardSide::compile(&offsets, &pins);
        assert!(canonical);
        assert!(program.packets[1].mask_start >= MASK_LIMIT);
        assert_eq!(
            program.restore(65, pins.len()),
            (offsets.clone(), pins.clone())
        );
        compare(&offsets, &pins, &vec![0xb7ad_32e1; words as usize], "wide");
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
