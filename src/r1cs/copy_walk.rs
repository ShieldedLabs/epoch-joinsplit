//! Intern the exported copy ports as frame-relative programs. Repeated
//! invocations share instructions and differ only in their frame bases.
use super::circuit::{CircuitLayout, Port, PortRuns, RunShape};
use std::collections::HashMap;

const FRAME_SHIFT: u32 = 16;
const LOCAL_MASK: u32 = (1 << FRAME_SHIFT) - 1;

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub(super) struct Program {
    ports: Vec<Instruction>,
    pub(super) addresses: Vec<u32>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
struct Instruction {
    start: u32,
    pattern: u32,
    constant: u64,
}

impl Program {
    pub(super) fn len(&self) -> usize {
        self.ports.len()
    }

    pub(super) fn push(&mut self, start: usize, constant: u64, pattern: u32) -> Option<()> {
        self.ports.push(Instruction {
            start: start.try_into().ok()?,
            constant,
            pattern,
        });
        Some(())
    }

    fn range(&self, i: usize) -> std::ops::Range<usize> {
        let end = self
            .ports
            .get(i + 1)
            .map_or(self.addresses.len(), |v| v.start as usize);
        self.ports[i].start as usize..end
    }

    // The run pattern describes the trailing operands. Only whole-word
    // operands need a borrowed slice of resolved addresses.
    pub(super) fn port<'a>(
        &'a self,
        i: usize,
        patterns: &'a [Box<[RunShape]>],
        batch: Option<&'a Batch>,
    ) -> Port<'a> {
        let op = self.ports[i];
        let shapes = &patterns[op.pattern as usize];
        let range = self.range(i);
        let split = range.end - shapes.len();
        let mut words = &self.addresses[range.start..split];
        if !words.is_empty()
            && let Some(b) = batch
        {
            let resolved = b.absolute_words.get_or_init(|| {
                self.addresses
                    .iter()
                    .map(|&a| resolve(a, &b.bases))
                    .collect()
            });
            words = &resolved[range.start..split];
        }
        Port {
            const_mask: op.constant,
            words,
            runs: PortRuns {
                shapes,
                words: &self.addresses[split..range.end],
                bases: batch.map_or(&[][..], |b| &b.bases),
            },
        }
    }
}
#[derive(Clone, Debug, Default, serde::Serialize, serde::Deserialize)]
pub(super) struct Batch {
    bases: Box<[u32]>,
    program: usize,
    start: usize,
    #[serde(skip)]
    absolute_words: std::sync::OnceLock<Box<[u32]>>,
}
#[derive(Clone, Debug, Default, serde::Serialize, serde::Deserialize)]
pub(crate) struct CopyWalk {
    #[serde(skip)]
    columns: Option<CopyColumns>,
    programs: Vec<Program>,
    batches: Vec<Batch>,
    len: usize,
}
/// A fixed copy map from a consecutive set of output lanes to bits of a
/// packed witness word. Constant masks refer to bit zero of the public unit.
#[derive(Clone, Copy, Debug, Hash, PartialEq, Eq, PartialOrd, Ord)]
pub enum CopyColumn {
    Run { source: u8, lane: u8, len: u8 },
    Unit(u64),
}

// Store a relative source once per program, shared by every batch using it.
#[derive(Clone, Copy, Debug)]
struct ColumnSlot {
    program: u32,
    op: u32,
    address: u32,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct CopyColumns {
    by_program: Vec<Vec<u32>>,
    columns: Vec<(CopyColumn, usize, Box<[ColumnSlot]>)>,
}

impl ColumnSlot {
    #[inline]
    fn location(self, batch: &Batch, unit: bool) -> (usize, usize) {
        let port = batch.start + self.op as usize;
        let m = if unit {
            0
        } else {
            resolve(self.address, &batch.bases) as usize / 2
        };
        (port, m)
    }
}

pub struct ColumnUses<'a> {
    batches: &'a [Batch],
    by_program: &'a [Vec<u32>],
    count: usize,
    slots: &'a [ColumnSlot],
    unit: bool,
}
impl ColumnUses<'_> {
    pub(crate) fn len(&self) -> usize {
        self.count
    }

    /// Visit all batches of a program together so the address and
    /// port offsets are shared by every use of the slot.
    #[inline]
    pub(crate) fn fold<T>(self, mut sum: T, step: impl Fn(T, usize, usize) -> T) -> T {
        let mut i = 0;
        while i < self.slots.len() {
            let slot = self.slots[i];
            let program = slot.program as usize;
            let ids = &self.by_program[program];
            let mut j = 0;
            while j < ids.len() {
                let batch = &self.batches[ids[j] as usize];
                let (port, m) = slot.location(batch, self.unit);
                sum = step(sum, port, m);
                j += 1;
            }
            i += 1;
        }
        sum
    }

    pub fn pairs(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        self.slots.iter().flat_map(move |slot| {
            let program = slot.program as usize;
            self.by_program[program].iter().map(move |&b| {
                let batch = &self.batches[b as usize];
                slot.location(batch, self.unit)
            })
        })
    }
}

impl CopyWalk {
    pub(super) fn build_columns(&mut self, shapes: &[Box<[RunShape]>]) {
        // An even frame base makes the packed half a property of the template.
        // The ordinary port iterator handles kernels with varying frame parity.
        if self
            .batches
            .iter()
            .any(|b| b.bases.iter().any(|v| v % 2 != 0))
        {
            return;
        }
        // Each program has a batch, and each instruction has a port.
        // Keep all three indices representable in the compact column table.
        if self.batches.len() > u32::MAX as usize || self.len > u32::MAX as usize {
            return;
        }
        let mut by_program = vec![Vec::new(); self.programs.len()];
        for (i, batch) in self.batches.iter().enumerate() {
            by_program[batch.program].push(i as u32);
        }
        let mut columns = std::collections::BTreeMap::<CopyColumn, (usize, Vec<ColumnSlot>)>::new();
        for (program, p) in self.programs.iter().enumerate() {
            for (j, op) in p.ports.iter().enumerate() {
                let range = p.range(j);
                let pattern = &shapes[op.pattern as usize];
                let whole = range.len() - pattern.len();
                let mut add = |kind, address| {
                    let (count, slots) = columns.entry(kind).or_default();
                    *count += by_program[program].len();
                    slots.push(ColumnSlot {
                        program: program as u32,
                        op: j as u32,
                        address,
                    });
                };
                if op.constant != 0 {
                    add(CopyColumn::Unit(op.constant), 0);
                }
                for (k, &addr) in p.addresses[range].iter().enumerate() {
                    let [src, lane, len] = if k < whole {
                        [0, 0, 64]
                    } else {
                        pattern[k - whole].bits
                    };
                    add(
                        CopyColumn::Run {
                            source: src + 64 * (addr % 2) as u8,
                            lane,
                            len,
                        },
                        addr,
                    );
                }
            }
        }
        self.columns = Some(CopyColumns {
            by_program,
            columns: columns
                .into_iter()
                .map(|(k, (count, v))| (k, count, v.into_boxed_slice()))
                .collect(),
        });
    }

    pub(crate) fn columns(&self) -> Option<&CopyColumns> {
        self.columns.as_ref()
    }
    pub(crate) fn column(&self, id: usize) -> (CopyColumn, ColumnUses<'_>) {
        let index = self.columns.as_ref().unwrap();
        let (kind, count, uses) = &index.columns[id];
        (
            *kind,
            ColumnUses {
                batches: &self.batches,
                by_program: &index.by_program,
                count: *count,
                slots: uses,
                unit: matches!(kind, CopyColumn::Unit(_)),
            },
        )
    }
}
impl CopyColumns {
    pub(crate) fn len(&self) -> usize {
        self.columns.len()
    }
}
impl CopyWalk {
    /// Preserve the order of slots within each program. Only the
    /// frame bases change, by even offsets, so lane profiles stay identical.
    pub(crate) fn rebase(&mut self, bases: &HashMap<u32, u32>) -> Result<(), String> {
        for b in &mut self.batches {
            for base in &mut b.bases {
                *base = *bases.get(base).ok_or("unknown copy base")?;
            }
            b.absolute_words.take();
        }
        Ok(())
    }

    pub(super) fn len(&self) -> usize {
        self.len
    }

    pub(super) fn visit_words(&self, mut visit: impl FnMut(u32)) {
        for b in &self.batches {
            for &a in &self.programs[b.program].addresses {
                visit(resolve(a, &b.bases));
            }
        }
    }

    pub(super) fn cursor(&self, i: usize) -> usize {
        self.batches
            .partition_point(|b| b.start <= i)
            .saturating_sub(1)
    }

    pub(super) fn port<'a>(
        &'a self,
        i: usize,
        batch: &mut usize,
        shapes: &'a [Box<[RunShape]>],
    ) -> Port<'a> {
        while self
            .batches
            .get(*batch + 1)
            .is_some_and(|next| i >= next.start)
        {
            *batch += 1;
        }
        let b = &self.batches[*batch];
        self.programs[b.program].port(i - b.start, shapes, Some(b))
    }
}

pub(super) fn resolve(addr: u32, bases: &[u32]) -> u32 {
    bases[(addr >> FRAME_SHIFT) as usize] + (addr & LOCAL_MASK)
}

/// Locate the frame owning each exported word. Leave small kernels,
/// overlapping layouts and references outside live frames literal.
pub(super) fn compile(c: &CircuitLayout, source: &Program) -> Option<CopyWalk> {
    if source.len() < 4096 {
        return None;
    }
    let mut groups = c.groups.clone();
    groups.sort_unstable_by_key(|g| g.word_base);
    let mut end = c.public_words;
    for g in &groups {
        let chip = c.defs.get(g.chip_idx)?;
        let stride = 1usize.checked_shl(chip.word_stride_log)?;
        if g.word_base < end || chip.used_words > stride {
            return None;
        }
        end = g
            .word_base
            .checked_add(stride.checked_mul(g.invocations)?)?;
    }
    let frame = |word: u32| {
        let w = word as usize;
        if w < c.public_words {
            return Some(0);
        }
        let i = groups.partition_point(|g| g.word_base <= w);
        let g = &groups[i.checked_sub(1)?];
        let chip = &c.defs[g.chip_idx];
        let offset = w - g.word_base;
        let local = offset % chip.word_stride();
        (offset / chip.word_stride() < g.invocations && local < chip.used_words)
            .then_some(word - local as u32)
    };

    let mut walk = CopyWalk {
        len: source.len(),
        ..Default::default()
    };
    let mut ids = HashMap::new();
    let mut slots = HashMap::new();
    let mut start = 0;
    while start < source.len() {
        let mut program = Program::default();
        let mut bases = Vec::new();
        slots.clear();
        // A new leading frame starts a batch. Number its frames in order
        // of first use so relocated repetitions have identical programs.
        for (i, op) in source.ports.iter().enumerate().skip(start) {
            let words = &source.addresses[source.range(i)];
            if i > start
                && let Some(&word) = words.first()
                && !slots.contains_key(&frame(word)?)
            {
                break;
            }
            program.push(program.addresses.len(), op.constant, op.pattern)?;
            for &word in words {
                let base = frame(word)?;
                let slot = *slots.entry(base).or_insert_with(|| {
                    bases.push(base);
                    bases.len() - 1
                });
                let local = word - base;
                if slot > LOCAL_MASK as usize || local > LOCAL_MASK {
                    return None;
                }
                program
                    .addresses
                    .push(((slot as u32) << FRAME_SHIFT) | local);
            }
        }
        let count = program.len();
        let next = ids.len();
        let id = *ids.entry(program).or_insert(next);
        walk.batches.push(Batch {
            start,
            program: id,
            bases: bases.into_boxed_slice(),
            ..Default::default()
        });
        start += count;
    }
    walk.programs.resize_with(ids.len(), Program::default);
    for (program, id) in ids {
        walk.programs[id] = program;
    }
    Some(walk)
}

#[cfg(test)]
mod tests {
    use super::super::circuit::{PatternIds, PortTable};
    use super::*;

    #[test]
    fn repeated_mixed_ports_survive_skips_and_relocation() {
        use super::super::circuit::ChipGroup;
        let mut c = CircuitLayout::load_kernel("tests/fixtures/product.iwk").unwrap();
        c.public_words = 2;
        c.defs[0].word_stride_log = 3;
        c.defs[0].used_words = 5;
        c.groups = vec![ChipGroup {
            chip_idx: 0,
            word_base: 8,
            invocations: 2048,
            packet_base: 0,
        }];
        let mut patterns = PatternIds::default();
        let mixed = patterns.intern(&[[3, 4, 5]]);
        let empty = patterns.intern(&[]);
        let mut source = Program::default();
        let mut relocation = HashMap::from([(0, 0)]);
        for i in 1..=2048 {
            let base = 8 * i;
            relocation.insert(base, base + 20000);
            source.push(source.addresses.len(), 9, mixed).unwrap();
            source.addresses.extend([base, 1, base + 4]);
            source.push(source.addresses.len(), 7, empty).unwrap();
        }
        let walk = compile(&c, &source).unwrap();
        assert_eq!(walk.programs.len(), 1);
        assert_eq!(walk.batches.len(), 2048);
        let mut ports = PortTable::generated(walk, patterns.finish());
        let sample = |ports: &PortTable, base| {
            let port = ports.iter().nth(4094).unwrap();
            assert_eq!(port.words, &[base, 1]);
            assert_eq!(port.runs.iter().next().unwrap().word, base + 4);
            let mut cross = ports.range(4093..4096);
            assert_eq!(cross.next().unwrap().const_mask, 7);
            assert_eq!(cross.next().unwrap().words, &[base, 1]);
        };
        sample(&ports, 16384);
        ports.walk.as_mut().unwrap().rebase(&relocation).unwrap();
        sample(&ports, 36384);
        // A reference in stride padding has no owner and must stay literal.
        source.addresses[0] = 13;
        assert!(compile(&c, &source).is_none());
    }

    #[test]
    fn column_slots_follow_relocated_batches() {
        let mut patterns = PatternIds::default();
        let whole = patterns.intern(&[]);
        let run = patterns.intern(&[[3, 7, 5]]);
        let program = Program {
            ports: vec![
                Instruction {
                    start: 0,
                    pattern: whole,
                    constant: 1,
                },
                Instruction {
                    start: 1,
                    pattern: run,
                    constant: 0,
                },
            ],
            // Relative address zero is a real word, distinct from the public unit.
            addresses: vec![0, 1],
        };
        let mut walk = CopyWalk {
            programs: vec![program],
            batches: [8, 12]
                .into_iter()
                .enumerate()
                .map(|(i, base)| Batch {
                    bases: Box::new([base]),
                    start: 2 * i,
                    ..Default::default()
                })
                .collect(),
            len: 4,
            columns: None,
        };
        let shapes = patterns.finish();
        walk.build_columns(&shapes);
        walk.rebase(&HashMap::from([(8, 20), (12, 40)])).unwrap();
        let columns = PortTable::generated(walk, shapes);
        let pairs: std::collections::BTreeMap<_, _> = columns
            .columns()
            .unwrap()
            .map(|(kind, uses)| {
                let pairs: Vec<_> = uses.pairs().collect();
                assert_eq!(pairs.len(), uses.len());
                let folded = uses.fold(Vec::new(), |mut acc, p, m| {
                    acc.push((p, m));
                    acc
                });
                assert_eq!(folded, pairs);
                (kind, pairs)
            })
            .collect();
        let run = |source, lane, len| CopyColumn::Run { source, lane, len };
        assert_eq!(pairs.len(), 3);
        assert_eq!(pairs[&CopyColumn::Unit(1)], [(0, 0), (2, 0)]);
        assert_eq!(pairs[&run(0, 0, 64)], [(0, 10), (2, 20)]);
        assert_eq!(pairs[&run(67, 7, 5)], [(1, 10), (3, 20)]);
    }
}
