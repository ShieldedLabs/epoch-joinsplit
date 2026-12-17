//! Replay the standalone Lean call-site packer. A reusable batch program addresses
//! local words relative to a sorted list of participating frame bases. Sorting
//! the bases preserves the exporter's global pin ordering during XOR and packing.
use std::collections::HashMap;

use super::circuit::{ArgSpan, CopyShape, Port, PortRuns, RunShape};

const BATCH_BITS: usize = 2048;
const FRAME_SHIFT: u32 = 16;
const LOCAL_MASK: u32 = (1 << FRAME_SHIFT) - 1;

#[derive(Clone, Debug, Default)]
struct Program {
    // Whole-word ports precede run ports in each program.
    ports: Vec<Instruction>,
    whole: usize,
    addresses: Vec<u32>,
}
#[derive(Clone, Copy, Debug)]
struct Instruction {
    start: u32,
    pattern: u32,
    constant: u64,
}
#[derive(Clone, Debug)]
struct Batch {
    bases: Box<[u32]>,
    program: usize,
    whole_start: usize,
    run_start: usize,
    absolute_words: std::sync::OnceLock<Box<[u32]>>,
}
#[derive(Clone, Debug, Default)]
pub(crate) struct CopyWalk {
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

#[derive(Clone, Debug, Default)]
pub(crate) struct CopyColumns {
    by_program: Vec<Vec<u32>>,
    starts: Vec<u32>,
    columns: Vec<(CopyColumn, usize, Box<[u8]>)>,
}

pub struct ColumnUses<'a> {
    walk: &'a CopyWalk,
    index: &'a CopyColumns,
    count: usize,
    deltas: &'a [u8],
}
impl ColumnUses<'_> {
    pub(crate) fn len(&self) -> usize {
        self.count
    }

    /// Visit every `(port, m)` use in order using a forward cursor over the
    /// monotonically increasing column ids, avoiding repeated full-range
    /// binary searches and `FlatMap` state-machine overhead.
    pub(crate) fn for_each_pair(&self, mut visit: impl FnMut(usize, usize)) {
        let starts = &self.index.starts;
        let mut program = 0usize;
        let mut lo = 0usize;
        let mut id = 0u32;
        let mut bytes = self.deltas.iter();
        while let Some(&first) = bytes.next() {
            let mut byte = first;
            let mut delta = u32::from(byte & 127);
            let mut shift = 7;
            while byte >= 128 {
                byte = *bytes.next().expect("complete column address");
                delta |= u32::from(byte & 127) << shift;
                shift += 7;
            }
            id += delta;
            if starts.get(program + 1).is_some_and(|&s| s <= id) {
                program += 1;
                if starts.get(program + 1).is_some_and(|&s| s <= id) {
                    program += starts[program + 1..].partition_point(|&s| s <= id);
                }
                lo = 0;
            }
            let local = (id - starts[program]) as usize;
            let p = &self.walk.programs[program];
            if p.ports
                .get(lo + 1)
                .is_some_and(|op| lo + 1 + op.start as usize <= local)
            {
                lo += 1;
                let rest = &p.ports[lo + 1..];
                if rest
                    .first()
                    .is_some_and(|op| lo + 1 + op.start as usize <= local)
                {
                    let mut step = 0;
                    let mut hi = rest.len();
                    while step < hi {
                        let mid = (step + hi) / 2;
                        if lo + 1 + mid + rest[mid].start as usize <= local {
                            step = mid + 1;
                        } else {
                            hi = mid;
                        }
                    }
                    lo += step;
                }
            }
            let unit = local == lo + p.ports[lo].start as usize;
            let addr = if unit { 0 } else { p.addresses[local - lo - 1] };
            let whole = lo < p.whole;
            for &b in &self.index.by_program[program] {
                let batch = &self.walk.batches[b as usize];
                let port = if whole {
                    batch.whole_start + lo
                } else {
                    batch.run_start + lo - p.whole
                };
                let m = if unit {
                    0
                } else {
                    resolve(addr, &batch.bases) as usize / 2
                };
                visit(port, m);
            }
        }
    }

    pub fn pairs(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        let mut bytes = self.deltas.iter();
        let mut id = 0u32;
        std::iter::from_fn(move || {
            let mut byte = *bytes.next()?;
            let mut delta = u32::from(byte & 127);
            let mut shift = 7;
            while byte >= 128 {
                byte = *bytes.next().expect("complete column address");
                delta |= u32::from(byte & 127) << shift;
                shift += 7;
            }
            id += delta;
            Some(id)
        })
        .flat_map(move |id| {
            let program = self.index.starts.partition_point(|&b| b <= id) - 1;
            let local = (id - self.index.starts[program]) as usize;
            let p = &self.walk.programs[program];
            // An instruction owns one slot for its constant and then all its words.
            let mut lo = 0;
            let mut hi = p.ports.len();
            while hi - lo > 1 {
                let mid = (lo + hi) / 2;
                if mid + p.ports[mid].start as usize <= local {
                    lo = mid
                } else {
                    hi = mid
                }
            }
            let unit = local == lo + p.ports[lo].start as usize;
            let addr = if unit { 0 } else { p.addresses[local - lo - 1] };
            self.index.by_program[program].iter().map(move |&b| {
                let batch = &self.walk.batches[b as usize];
                let port = if lo < p.whole {
                    batch.whole_start + lo
                } else {
                    batch.run_start + lo - p.whole
                };
                let m = if unit {
                    0
                } else {
                    resolve(addr, &batch.bases) as usize / 2
                };
                (port, m)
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
        let mut by_program = vec![Vec::new(); self.programs.len()];
        for (i, batch) in self.batches.iter().enumerate() {
            by_program[batch.program].push(i as u32);
        }
        let mut columns = std::collections::BTreeMap::<CopyColumn, (u32, usize, Vec<u8>)>::new();
        let mut base = 0usize;
        let mut starts = Vec::new();
        for (program, p) in self.programs.iter().enumerate() {
            if base + p.ports.len() + p.addresses.len() > u32::MAX as usize {
                return;
            }
            starts.push(base as u32);
            for (j, op) in p.ports.iter().enumerate() {
                let whole = j < p.whole;
                let first = base + j + op.start as usize;
                let mut add = |kind, index: usize| {
                    let (last, count, bytes) = columns.entry(kind).or_default();
                    *count += by_program[program].len();
                    let mut delta = (first + index) as u32 - *last;
                    *last += delta;
                    while delta >= 128 {
                        bytes.push(delta as u8 | 128);
                        delta >>= 7;
                    }
                    bytes.push(delta as u8);
                };
                if op.constant != 0 {
                    add(CopyColumn::Unit(op.constant), 0);
                }
                let end = p
                    .ports
                    .get(j + 1)
                    .map_or(p.addresses.len(), |v| v.start as usize);
                for (k, &addr) in p.addresses[op.start as usize..end].iter().enumerate() {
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
                        k + 1,
                    );
                }
            }
            base += p.ports.len() + p.addresses.len();
        }
        self.columns = Some(CopyColumns {
            by_program,
            starts,
            columns: columns
                .into_iter()
                .map(|(k, (_, count, v))| (k, count, v.into_boxed_slice()))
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
                deltas: uses,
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
        let start = op.start as usize;
        let end = p
            .ports
            .get(j + 1)
            .map_or(p.addresses.len(), |x| x.start as usize);
        WalkPort {
            const_mask: op.constant,
            whole: if whole { start..end } else { 0..0 },
            program: p,
            batch: b,
            runs: PortRuns {
                words: if whole { &[] } else { &p.addresses[start..end] },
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
    addresses: Vec<u32>,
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
    circuit: &'a CopyShape<'a>,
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
        let site = &self.circuit.defs[node.chip_idx].calls[s.index];
        f(self.base(s.node));
        f(self.base(self.child(s)));
        for a in &site.arg_spans {
            if let ArgSpan::ChildOut { call_idx, .. } = a {
                f(self.base(node.child_nodes[*call_idx as usize] as usize))
            }
        }
    }
    fn equations(&self, sites: &[Site], public: bool, bases: &[u32]) -> Vec<Equation> {
        let c = self.circuit;
        let slot = |n| bases.binary_search(&self.base(n)).unwrap() as u32;
        let mut eqs = Vec::new();
        if public {
            let root = slot(0);
            let pub_slot = bases.binary_search(&0).unwrap() as u32;
            for bit in 0..c.defs[0].input_bits as u32 {
                let mut e = Equation::default();
                e.add(root, bit + 1);
                e.add(pub_slot, 65 + bit);
                eqs.push(e);
            }
        }
        for &s in sites {
            let node = c.nodes.frame(s.node);
            let site = &c.defs[node.chip_idx].calls[s.index];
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
                    for &p in callee.output.form(j as usize).iter() {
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
                for &p in callee.output.form(j).iter() {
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
struct Compiler<'a> {
    frames: Frames<'a>,
    cache: HashMap<Vec<u32>, usize>,
    walk: CopyWalk,
    next_whole: usize,
    next_run: usize,
    patterns: super::circuit::PatternIds,
}
impl Compiler<'_> {
    fn batch(&mut self, sites: &[Site], public: bool) -> Option<()> {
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
        let id = if let Some(&id) = self.cache.get(&key) {
            id
        } else {
            let (whole, runs) = pack(self.frames.equations(sites, public, &bases));
            let mut prog = Program {
                whole: whole.len(),
                ..Default::default()
            };
            for op in whole.iter().chain(&runs) {
                let pat = self.patterns.intern(&op.runs);
                prog.ports.push(Instruction {
                    start: prog.addresses.len().try_into().ok()?,
                    pattern: pat,
                    constant: op.constant,
                });
                prog.addresses.extend_from_slice(&op.addresses);
            }
            let id = self.walk.programs.len();
            self.walk.programs.push(prog);
            self.cache.insert(key, id);
            id
        };
        let prog = &self.walk.programs[id];
        self.walk.batches.push(Batch {
            bases: bases.into_boxed_slice(),
            program: id,
            whole_start: self.next_whole,
            run_start: self.next_run,
            absolute_words: Default::default(),
        });
        self.next_whole += prog.whole;
        self.next_run += prog.ports.len() - prog.whole;
        Some(())
    }
}

pub(super) fn compile(c: &CopyShape<'_>, num_ports: usize) -> Option<super::circuit::PortTable> {
    // Small kernels keep the direct index. IWK1 also permits custom public
    // bindings and other port orders; an exact-match failure keeps that index.
    if num_ports < 4096
        || c.nodes.is_empty()
        || c.nodes.frame(0).chip_idx != 0
        || c.defs.is_empty()
        || c.defs[0].input_bits >= ((1 << 16) - 1) * 64
    {
        return None;
    }
    let mut counts = Vec::new();
    for chip in c.defs {
        if chip.used_words > 1 << 16 || chip.local_bits > 1 << 22 {
            return None;
        }
        let last = (chip.used_words * 64) as u32;
        if chip.input_bits > last as usize
            || chip.output.iter().any(|f| f.iter().any(|&p| p > last))
        {
            return None;
        }
        let mut sizes = Vec::new();
        for site in &chip.calls {
            let callee = c.defs.get(site.callee_idx as usize)?;
            if site.ret_pin != 0 && site.ret_bits as usize > callee.output.len()
                || site.expected.len() > callee.output.len()
                || site.ret_pin != 0
                    && site.ret_pin.checked_add(site.ret_bits.saturating_sub(1))? > last
                || site.expected.iter().any(|f| f.iter().any(|&p| p > last))
                || site
                    .arg_spans
                    .iter()
                    .map(|a| span_len(a) as u64)
                    .sum::<u64>()
                    != callee.input_bits as u64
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
                    let other = chip.calls.get(*call_idx as usize)?;
                    if *start_bit as usize + *len as usize
                        > c.defs.get(other.callee_idx as usize)?.output.len()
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
            || node.child_nodes.len() != chip.calls.len()
        {
            return None;
        }
        for (site, &child) in chip.calls.iter().zip(node.child_nodes) {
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
        walk: CopyWalk {
            whole: c.whole_ports,
            len: num_ports,
            ..Default::default()
        },
        next_whole: 0,
        next_run: c.whole_ports,
        patterns: Default::default(),
    };
    let mut pending = Vec::new();
    let mut size = c.defs[0].input_bits;
    let mut public = true;
    for (n, node) in c.nodes.frames().enumerate() {
        for (i, &count) in counts[node.chip_idx].iter().enumerate() {
            if count != 0 {
                pending.push(Site { node: n, index: i })
            }
            size += count;
            if size >= BATCH_BITS {
                compiler.batch(&pending, public)?;
                public = false;
                pending.clear();
                size = 0
            }
        }
    }
    if !pending.is_empty() || public {
        compiler.batch(&pending, public)?
    }
    if compiler.next_whole != c.whole_ports || compiler.next_run != num_ports {
        return None;
    }
    Some(super::circuit::PortTable::generated(
        compiler.walk,
        compiler.patterns.finish(),
    ))
}
