//! Replay the standalone Lean call-site packer. A reusable batch program addresses
//! local words relative to a sorted list of participating frame bases. Sorting
//! the bases preserves the exporter's global pin ordering during XOR and packing.
use rayon::prelude::*;
use std::collections::HashMap;

use super::circuit::{ArgSpan, CircuitLayout, PatternIds, Port, PortRuns, PortTable, RunShape};

const BATCH_BITS: usize = 2048;
const FRAME_SHIFT: u32 = 16;
const LOCAL_MASK: u32 = (1 << FRAME_SHIFT) - 1;

#[derive(Clone, Debug, Default, serde::Serialize, serde::Deserialize)]
pub(super) struct Program {
    // In a frame-relative program whole-word ports precede run ports.
    ports: Vec<Instruction>,
    whole: usize,
    pub(super) addresses: Vec<u32>,
}
#[derive(Clone, Copy, Debug, serde::Serialize, serde::Deserialize)]
struct Instruction {
    start: u32,
    pattern: u32,
    constant: u64,
}

impl Program {
    pub(super) fn len(&self) -> usize {
        self.ports.len()
    }

    pub(super) fn push(
        &mut self,
        constant: u64,
        pattern: u32,
        words: impl IntoIterator<Item = u32>,
    ) -> Option<()> {
        self.ports.push(Instruction {
            start: self.addresses.len().try_into().ok()?,
            constant,
            pattern,
        });
        self.addresses.extend(words);
        Some(())
    }

    fn range(&self, i: usize) -> std::ops::Range<usize> {
        let end = self
            .ports
            .get(i + 1)
            .map_or(self.addresses.len(), |v| v.start as usize);
        self.ports[i].start as usize..end
    }

    // A literal port can mix whole words and runs. The pattern gives the
    // number of trailing addresses that belong to runs.
    pub(super) fn port<'a>(&'a self, i: usize, patterns: &'a [Box<[RunShape]>]) -> Port<'a> {
        let op = self.ports[i];
        let shapes = &patterns[op.pattern as usize];
        let addresses = &self.addresses[self.range(i)];
        let (words, runs) = addresses.split_at(addresses.len() - shapes.len());
        Port {
            const_mask: op.constant,
            words,
            runs: PortRuns {
                shapes,
                words: runs,
                bases: &[],
            },
        }
    }
}
#[derive(Clone, Debug, Default, serde::Serialize, serde::Deserialize)]
struct Batch {
    bases: Box<[u32]>,
    program: usize,
    whole_start: usize,
    run_start: usize,
    #[serde(skip)]
    absolute_words: std::sync::OnceLock<Box<[u32]>>,
}
#[derive(Clone, Debug, Default, serde::Serialize, serde::Deserialize)]
pub(crate) struct CopyWalk {
    #[serde(skip)]
    columns: Option<CopyColumns>,
    programs: Vec<Program>,
    batches: Vec<Batch>,
    whole: usize,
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
    fn location(self, whole: usize, batch: &Batch, unit: bool) -> (usize, usize) {
        let op = self.op as usize;
        let port = if op < whole {
            batch.whole_start + op
        } else {
            batch.run_start + (op - whole)
        };
        let m = if unit {
            0
        } else {
            resolve(self.address, &batch.bases) as usize / 2
        };
        (port, m)
    }
}

pub struct ColumnUses<'a> {
    walk: &'a CopyWalk,
    index: &'a CopyColumns,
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
            let whole = self.walk.programs[program].whole;
            let ids = &self.index.by_program[program];
            let mut j = 0;
            while j < ids.len() {
                let batch = &self.walk.batches[ids[j] as usize];
                let (port, m) = slot.location(whole, batch, self.unit);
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
            let whole = self.walk.programs[program].whole;
            self.index.by_program[program].iter().map(move |&b| {
                let batch = &self.walk.batches[b as usize];
                slot.location(whole, batch, self.unit)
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
                let whole = j < p.whole;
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
                for (k, &addr) in p.addresses[p.range(j)].iter().enumerate() {
                    let [src, lane, len] = if whole {
                        [0, 0, 64]
                    } else {
                        shapes[op.pattern as usize][k].bits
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
                walk: self,
                index,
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
/// Whole-word references use exactly the same relative addresses as subword runs.
pub(super) struct WalkPort<'a> {
    pub(super) const_mask: u64,
    pub(super) runs: PortRuns<'a>,
    whole: std::ops::Range<usize>,
    program: &'a Program,
    batch: &'a Batch,
}

impl<'a> WalkPort<'a> {
    pub(super) fn words(&self) -> impl ExactSizeIterator<Item = u32> + '_ {
        self.program.addresses[self.whole.clone()]
            .iter()
            .map(|&a| resolve(a, &self.batch.bases))
    }

    // The legacy iterator exposes a borrowed slice of absolute whole-word
    // addresses. Expand only batches explicitly requested through that API.
    pub(super) fn as_port(&self) -> Port<'a> {
        let words = if self.whole.is_empty() {
            &[][..]
        } else {
            let all = self.batch.absolute_words.get_or_init(|| {
                let p = self.program;
                let end = p
                    .ports
                    .get(p.whole)
                    .map_or(p.addresses.len(), |op| op.start as usize);
                p.addresses[..end]
                    .iter()
                    .map(|&a| resolve(a, &self.batch.bases))
                    .collect()
            });
            &all[self.whole.clone()]
        };
        Port {
            const_mask: self.const_mask,
            words,
            runs: self.runs,
        }
    }
}

impl CopyWalk {
    /// Preserve the exporter's order of slots within each program. Only the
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

    pub(super) fn whole_ports(&self) -> usize {
        self.whole
    }

    pub(super) fn visit_words(&self, mut visit: impl FnMut(u32)) {
        for b in &self.batches {
            for &a in &self.programs[b.program].addresses {
                visit(resolve(a, &b.bases));
            }
        }
    }

    pub(super) fn cursor(&self, i: usize) -> usize {
        if i < self.whole {
            self.batches
                .partition_point(|b| b.whole_start <= i)
                .saturating_sub(1)
        } else {
            self.batches
                .partition_point(|b| b.run_start <= i)
                .saturating_sub(1)
        }
    }

    pub(super) fn port<'a>(
        &'a self,
        i: usize,
        batch: &mut usize,
        shapes: &'a [Box<[RunShape]>],
    ) -> WalkPort<'a> {
        let whole = i < self.whole;
        if i == self.whole {
            *batch = self.cursor(i);
        }
        while let Some(next) = self.batches.get(*batch + 1) {
            if i < if whole {
                next.whole_start
            } else {
                next.run_start
            } {
                break;
            }
            *batch += 1;
        }
        let b = &self.batches[*batch];
        let p = &self.programs[b.program];
        let j = if whole {
            i - b.whole_start
        } else {
            p.whole + i - b.run_start
        };
        let op = p.ports[j];
        let range = p.range(j);
        WalkPort {
            const_mask: op.constant,
            whole: if whole { range.clone() } else { 0..0 },
            program: p,
            batch: b,
            runs: PortRuns {
                words: if whole { &[] } else { &p.addresses[range] },
                shapes: &shapes[op.pattern as usize],
                bases: &b.bases,
            },
        }
    }
}

pub(super) fn resolve(addr: u32, bases: &[u32]) -> u32 {
    bases[(addr >> FRAME_SHIFT) as usize] + (addr & LOCAL_MASK)
}

// One raw equation per bound input, expected output, return bit or public bit.
// References are normalized in GF(2) before grouping contiguous bits.
#[derive(Default, PartialEq, Eq)]
struct Equation {
    pins: smallvec::SmallVec<[u64; 2]>,
    constant: bool,
}
impl Equation {
    fn add(&mut self, slot: u32, pin: u32) {
        if pin == 0 {
            self.constant ^= true
        } else {
            self.pins
                .push((u64::from(slot) << (FRAME_SHIFT + 6)) + u64::from(pin - 1))
        }
    }
    fn normalize(&mut self) {
        self.pins.sort_unstable();
        let mut out = 0;
        let mut i = 0;
        while i < self.pins.len() {
            let v = self.pins[i];
            let start = i;
            while i < self.pins.len() && self.pins[i] == v {
                i += 1
            }
            if (i - start) % 2 != 0 {
                self.pins[out] = v;
                out += 1
            }
        }
        self.pins.truncate(out);
    }
    fn follows(&self, base: &Self, offset: usize) -> bool {
        self.pins.len() == base.pins.len()
            && self
                .pins
                .iter()
                .zip(&base.pins)
                .all(|(&p, &q)| p == q + offset as u64 && p / 64 == q / 64)
    }
}
#[derive(Default)]
struct Packed {
    addresses: smallvec::SmallVec<[u32; 2]>,
    runs: Vec<[u8; 3]>,
    constant: u64,
    used: u8,
}

fn pack(mut eqs: Vec<Equation>) -> (Vec<Packed>, Vec<Packed>) {
    for e in &mut eqs {
        e.normalize()
    }
    eqs.retain(|e| e.constant || !e.pins.is_empty());
    let mut whole = Vec::new();
    let mut leftover = Vec::new();
    let mut i = 0;
    while i < eqs.len() {
        let base = &eqs[i];
        if base.pins.iter().all(|p| p % 64 == 0)
            && i + 64 <= eqs.len()
            && (1..64).all(|j| eqs[i + j].follows(base, j))
        {
            let constant = (0..64).fold(0, |m, j| m | (u64::from(eqs[i + j].constant) << j));
            whole.push(Packed {
                addresses: base.pins.iter().map(|p| (p / 64) as u32).collect(),
                constant,
                ..Default::default()
            });
            i += 64;
        } else {
            if leftover.last() != Some(&base) {
                leftover.push(base)
            }
            i += 1;
        }
    }
    // Lean uses strict > in mergeSort, taking the right bundle on ties.
    let mut lengths: [Vec<(usize, u64)>; 64] = std::array::from_fn(|_| Vec::new());
    let mut i = 0;
    while i < leftover.len() {
        let mut n = 1;
        let mut mask = u64::from(leftover[i].constant);
        while n < 64 && i + n < leftover.len() && leftover[i + n].follows(leftover[i], n) {
            mask |= u64::from(leftover[i + n].constant) << n;
            n += 1;
        }
        lengths[n - 1].push((i, mask));
        i += n;
    }
    let mut runs: Vec<Packed> = Vec::new();
    for (k, bundles) in lengths.iter().enumerate().rev() {
        let len = (k + 1) as u8;
        let mut first = 0; // Earlier bins which failed this size can only get fuller.
        for &(i, mask) in bundles.iter().rev() {
            while first < runs.len() && runs[first].used > 64 - len {
                first += 1
            }
            if first == runs.len() {
                runs.push(Packed::default())
            }
            let p = &mut runs[first];
            p.constant |= mask << p.used;
            for &pin in &leftover[i].pins {
                p.addresses.push((pin / 64) as u32);
                p.runs.push([(pin % 64) as u8, p.used, len]);
            }
            p.used += len;
        }
    }
    (whole, runs)
}

#[derive(Clone, Copy)]
struct Site {
    node: usize,
    index: usize,
}

// Compute addresses using the same fixed frame calls used by the witness writer.
struct Frames<'a> {
    circuit: &'a CircuitLayout,
    bases: Vec<u32>,
}
impl Frames<'_> {
    fn base(&self, node: usize) -> u32 {
        self.bases[node]
    }
    fn child(&self, s: Site) -> usize {
        self.circuit.nodes.frame(s.node).child_nodes[s.index] as usize
    }
    fn visit_bases(&self, s: Site, mut f: impl FnMut(u32)) {
        let node = self.circuit.nodes.frame(s.node);
        let site = &self.circuit.defs[node.chip_idx].program.calls[s.index];
        f(self.base(s.node));
        f(self.base(self.child(s)));
        for a in &site.arg_spans {
            if let ArgSpan::ChildOut { call_idx, .. } = a {
                f(self.base(node.child_nodes[*call_idx as usize] as usize))
            }
        }
    }
    fn equations(&self, template: &Template, bases: &[u32]) -> Vec<Equation> {
        let c = self.circuit;
        let slot = |n| bases.binary_search(&self.base(n)).unwrap() as u32;
        let mut eqs = Vec::with_capacity(template.bits);
        if template.batch == 0 {
            let root = slot(0);
            let pub_slot = bases.binary_search(&0).unwrap() as u32;
            for bit in 0..c.defs[0].program.input_bits as u32 {
                let mut e = Equation::default();
                e.add(root, bit + 1);
                e.add(pub_slot, 65 + bit);
                eqs.push(e);
            }
        }
        for &s in &template.sites {
            let node = c.nodes.frame(s.node);
            let site = &c.defs[node.chip_idx].program.calls[s.index];
            let parent = slot(s.node);
            let child = slot(self.child(s));
            let callee = &c.defs[site.callee_idx as usize];
            let mut in_pin = 1;
            for span in &site.arg_spans {
                let count = span_len(span);
                if !matches!(span, ArgSpan::Priv { .. }) {
                    for j in 0..count {
                        let mut e = Equation::default();
                        e.add(child, in_pin + j);
                        match span {
                            ArgSpan::Zero { .. } => (),
                            ArgSpan::One { .. } => e.constant = true,
                            ArgSpan::Pins { start_pin, .. } => e.add(parent, start_pin + j),
                            ArgSpan::Form(form) => {
                                for &p in form {
                                    e.add(parent, p)
                                }
                            }
                            ArgSpan::ChildOut {
                                call_idx,
                                start_bit,
                                ..
                            } => {
                                let n = node.child_nodes[*call_idx as usize] as usize;
                                let from = slot(n);
                                for &p in c.defs[c.nodes.frame(n).chip_idx]
                                    .program
                                    .output
                                    .form((start_bit + j) as usize)
                                    .iter()
                                {
                                    e.add(from, p)
                                }
                            }
                            ArgSpan::Priv { .. } => unreachable!(),
                        }
                        eqs.push(e);
                    }
                }
                in_pin += count;
            }
            if site.ret_pin != 0 {
                for j in 0..site.ret_bits {
                    let mut e = Equation::default();
                    e.add(parent, site.ret_pin + j);
                    for &p in callee.program.output.form(j as usize).iter() {
                        e.add(child, p)
                    }
                    eqs.push(e);
                }
            }
            for (j, form) in site.expected.iter().enumerate() {
                let mut e = Equation::default();
                for &p in form.iter() {
                    e.add(parent, p)
                }
                for &p in callee.program.output.form(j).iter() {
                    e.add(child, p)
                }
                eqs.push(e);
            }
        }
        eqs
    }
}
fn span_len(s: &ArgSpan) -> u32 {
    match s {
        ArgSpan::Form(_) => 1,
        ArgSpan::Pins { len, .. }
        | ArgSpan::Zero { len }
        | ArgSpan::One { len }
        | ArgSpan::Priv { len, .. }
        | ArgSpan::ChildOut { len, .. } => *len,
    }
}

// One representative batch per distinct relative layout. Only the first
// batch includes the public bindings.
struct Template {
    batch: usize,
    sites: Vec<Site>,
    bits: usize,
}
struct Compiler<'a> {
    frames: Frames<'a>,
    cache: HashMap<Vec<u32>, usize>,
    templates: Vec<Template>,
    batches: Vec<Batch>,
}
impl Compiler<'_> {
    fn batch(&mut self, sites: &[Site], bits: usize) -> Option<()> {
        let public = self.batches.is_empty();
        let c = self.frames.circuit;
        let mut bases = Vec::new();
        if public {
            bases.extend([0, self.frames.base(0)])
        }
        for &s in sites {
            self.frames.visit_bases(s, |b| bases.push(b))
        }
        bases.sort_unstable();
        bases.dedup();
        if bases.len() > 1 << 16 {
            return None;
        }
        let mut key = vec![u32::from(public)];
        for &s in sites {
            key.push(c.nodes.frame(s.node).chip_idx as u32);
            key.push(s.index as u32);
            self.frames
                .visit_bases(s, |b| key.push(bases.binary_search(&b).unwrap() as u32));
        }
        let program = *self.cache.entry(key).or_insert_with(|| {
            let id = self.templates.len();
            self.templates.push(Template {
                batch: self.batches.len(),
                sites: sites.to_vec(),
                bits,
            });
            id
        });
        self.batches.push(Batch {
            bases: bases.into_boxed_slice(),
            program,
            ..Default::default()
        });
        Some(())
    }

    fn finish(mut self, num_ports: usize) -> Option<PortTable> {
        drop(self.cache);
        // Pack independent templates in parallel. Collect in first-use order
        // so pattern IDs and port offsets are independent of scheduling.
        let packed: Vec<_> = self
            .templates
            .into_par_iter()
            .map(|t| pack(self.frames.equations(&t, &self.batches[t.batch].bases)))
            .collect();
        let mut patterns = PatternIds::default();
        let mut programs = Vec::with_capacity(packed.len());
        for (whole, runs) in packed {
            let mut prog = Program {
                whole: whole.len(),
                ports: Vec::with_capacity(whole.len() + runs.len()),
                addresses: Vec::new(),
            };
            for op in whole.iter().chain(&runs) {
                prog.push(
                    op.constant,
                    patterns.intern(&op.runs),
                    op.addresses.iter().copied(),
                )?;
            }
            programs.push(prog);
        }
        let whole_ports = self.frames.circuit.whole_ports;
        let mut whole = 0;
        let mut run = whole_ports;
        for batch in &mut self.batches {
            batch.whole_start = whole;
            batch.run_start = run;
            let p = &programs[batch.program];
            whole += p.whole;
            run += p.ports.len() - p.whole;
        }
        if whole != whole_ports || run != num_ports {
            return None;
        }
        let walk = CopyWalk {
            programs,
            batches: self.batches,
            whole,
            len: num_ports,
            columns: None,
        };
        Some(PortTable::generated(walk, patterns.finish()))
    }
}

pub(super) fn compile(c: &CircuitLayout, num_ports: usize) -> Option<PortTable> {
    // Small kernels keep the direct index. IWK1 also permits custom public
    // bindings and other port orders; an exact-match failure keeps that index.
    if num_ports < 4096
        || c.nodes.is_empty()
        || c.nodes.frame(0).chip_idx != 0
        || c.defs.is_empty()
        || c.defs[0].program.input_bits >= ((1 << 16) - 1) * 64
    {
        return None;
    }
    let mut counts = Vec::new();
    for chip in &c.defs {
        if chip.used_words > 1 << 16 || chip.program.local_bits > 1 << 22 {
            return None;
        }
        let last = (chip.used_words * 64) as u32;
        if chip.program.input_bits > last as usize
            || chip
                .program
                .output
                .iter()
                .any(|f| f.iter().any(|&p| p > last))
        {
            return None;
        }
        let mut sizes = Vec::new();
        for site in &chip.program.calls {
            let callee = c.defs.get(site.callee_idx as usize)?;
            if site.ret_pin != 0 && site.ret_bits as usize > callee.program.output.len()
                || site.expected.len() > callee.program.output.len()
                || site.ret_pin != 0
                    && site.ret_pin.checked_add(site.ret_bits.saturating_sub(1))? > last
                || site.expected.iter().any(|f| f.iter().any(|&p| p > last))
                || site
                    .arg_spans
                    .iter()
                    .map(|a| span_len(a) as u64)
                    .sum::<u64>()
                    != callee.program.input_bits as u64
            {
                return None;
            }
            let mut n = if site.ret_pin == 0 {
                0
            } else {
                site.ret_bits as usize
            };
            n += site.expected.len();
            for arg in &site.arg_spans {
                match arg {
                    ArgSpan::Pins { start_pin, len }
                        if start_pin.checked_add(len.saturating_sub(1))? > last =>
                    {
                        return None;
                    }
                    ArgSpan::Form(f) if f.iter().any(|&p| p > last) => return None,
                    _ => {}
                }
                if let ArgSpan::ChildOut {
                    call_idx,
                    start_bit,
                    len,
                } = arg
                {
                    let other = chip.program.calls.get(*call_idx as usize)?;
                    if *start_bit as usize + *len as usize
                        > c.defs.get(other.callee_idx as usize)?.program.output.len()
                    {
                        return None;
                    }
                }
                if !matches!(arg, ArgSpan::Priv { .. }) {
                    n += span_len(arg) as usize
                }
            }
            sizes.push(n);
        }
        counts.push(sizes);
    }
    let mut bases = Vec::with_capacity(c.nodes.len());
    for node in c.nodes.frames() {
        let chip = c.defs.get(node.chip_idx)?;
        let group = c.groups.get((*c.group_of_chip.get(node.chip_idx)?)?)?;
        if group.chip_idx != node.chip_idx
            || node.inv_idx >= group.invocations
            || node.child_nodes.len() != chip.program.calls.len()
        {
            return None;
        }
        for (site, &child) in chip.program.calls.iter().zip(node.child_nodes) {
            if child as usize >= c.nodes.len()
                || c.nodes.frame(child as usize).chip_idx != site.callee_idx as usize
            {
                return None;
            }
        }
        let base = u32::try_from(
            group.word_base.checked_add(
                node.inv_idx
                    .checked_mul(1usize.checked_shl(chip.word_stride_log)?)?,
            )?,
        )
        .ok()?;
        base.checked_add(chip.used_words.saturating_sub(1) as u32)?;
        bases.push(base);
    }
    let mut compiler = Compiler {
        frames: Frames { circuit: c, bases },
        cache: HashMap::new(),
        templates: Vec::new(),
        batches: Vec::new(),
    };
    let mut pending = Vec::new();
    let mut size = c.defs[0].program.input_bits;
    for (n, node) in c.nodes.frames().enumerate() {
        for (i, &count) in counts[node.chip_idx].iter().enumerate() {
            if count != 0 {
                pending.push(Site { node: n, index: i })
            }
            size += count;
            if size >= BATCH_BITS {
                compiler.batch(&pending, size)?;
                pending.clear();
                size = 0
            }
        }
    }
    if !pending.is_empty() || compiler.batches.is_empty() {
        compiler.batch(&pending, size)?
    }
    compiler.finish(num_ports)
}

#[cfg(test)]
mod tests {
    use super::*;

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
            whole: 1,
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
                    whole_start: i,
                    run_start: 2 + i,
                    ..Default::default()
                })
                .collect(),
            whole: 2,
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
        assert_eq!(pairs[&CopyColumn::Unit(1)], [(0, 0), (1, 0)]);
        assert_eq!(pairs[&run(0, 0, 64)], [(0, 10), (1, 20)]);
        assert_eq!(pairs[&run(67, 7, 5)], [(2, 10), (3, 20)]);
    }
}
