//! Recovery placement. The stable group order, first fit and pad order determine
//! the committed coordinates. Changing any of them changes the wire protocol.
use crate::field::F128;
use crate::inner::skip::SKIP_LANES;
use crate::inner::{FROB_ROUNDS, InnerPads};
use crate::outer::MaskSchedule;
use crate::r1cs::circuit::CircuitLayout;

struct SlotSet(crate::phase_buffer::PhaseBuffer<u64>);
impl SlotSet {
    fn new(len: usize) -> Self {
        Self(crate::phase_buffer::PhaseBuffer::filled(
            len.div_ceil(64),
            0,
        ))
    }
    fn has(&self, i: usize) -> bool {
        self.0[i / 64] & (1 << (i % 64)) != 0
    }
    fn mark(&mut self, i: usize) {
        self.0[i / 64] |= 1 << (i % 64);
    }
    fn chunks(range: std::ops::Range<usize>) -> impl Iterator<Item = (usize, u64)> {
        let mut lo = range.start;
        std::iter::from_fn(move || {
            if lo == range.end {
                return None;
            }
            let n = (64 - lo % 64).min(range.end - lo);
            let item = (lo / 64, (u64::MAX >> (64 - n)) << (lo % 64));
            lo += n;
            Some(item)
        })
    }
    fn mark_range(&mut self, range: std::ops::Range<usize>) {
        for (i, mask) in Self::chunks(range) {
            self.0[i] |= mask;
        }
    }
    fn overlaps(&self, range: std::ops::Range<usize>) -> bool {
        Self::chunks(range).any(|(i, mask)| self.0[i] & mask != 0)
    }
}

/// Only the non-circuit locations survive preparation. The private addresses
/// are already part of the frame groups and the copy programs.
pub struct CompositionLayout {
    pub log_block_size: usize,
    pub helpers: [usize; 3],
    pub addr_pad_a: usize,
    pub addr_pad_b: usize,
    pub addr_pad_frob: [usize; FROB_ROUNDS],
    pub addr_pad_skip: [usize; SKIP_LANES - 1],
    pub addr_pad_sumcheck: Vec<(usize, usize)>,
}

impl CompositionLayout {
    pub fn compile(circuit: &mut CircuitLayout, schedule: &MaskSchedule) -> Result<Self, String> {
        let n = schedule.word_len();
        if circuit.num_words() / 2 != n {
            return Err("unexpected word length".into());
        }
        let prefix = 2 * schedule.block_size();
        if circuit.public_words % 2 != 0 || circuit.public_words / 2 > prefix || prefix >= n {
            return Err("invalid public prefix".into());
        }
        let mut taken = SlotSet::new(n);
        taken.mark_range(0..prefix);
        for i in schedule.marked_addresses() {
            taken.mark(i);
        }

        // First fit by decreasing total span. A single new base per group
        // preserves stride, local pins, packet order and repeated profiles.
        let mut groups: Vec<_> = circuit.groups.iter_mut().collect();
        groups.sort_by_key(|g| {
            std::cmp::Reverse(g.invocations * circuit.defs[g.chip_idx].word_stride())
        });
        let mut bases = std::collections::HashMap::new();
        bases.insert(0, 0); // public input lives outside the commitment
        for g in groups {
            let chip = &circuit.defs[g.chip_idx];
            let stride = chip.word_stride() / 2;
            let used = chip.used_words.div_ceil(2);
            if stride == 0
                || g.word_base % 2 != 0
                || used == 0
                || used > stride
                || g.invocations == 0
            {
                return Err("unaligned frame".into());
            }
            // Leave the first pair for a possible mask. Other groups may
            // occupy slack, so reserve only the live interval of each frame.
            let mut start = prefix.next_multiple_of(stride) + 1;
            let span = (g.invocations - 1) * stride + used;
            loop {
                if start + span > n {
                    return Err(format!("cannot place {}", chip.name));
                }
                let collision = (start..start + span)
                    .step_by(stride)
                    .find(|&i| taken.overlaps(i..i + used));
                let Some(i) = collision else { break };
                // Every candidate from start through i includes this conflict.
                start = i + stride;
            }
            for f in 0..g.invocations {
                let addr = start + f * stride;
                taken.mark_range(addr..addr + used);
                let old = g.word_base + f * chip.word_stride();
                if bases.insert(old as u32, (2 * addr) as u32).is_some() {
                    return Err("duplicate frame base".into());
                }
            }
            g.word_base = 2 * start;
        }
        circuit
            .ports
            .walk
            .as_mut()
            .ok_or("missing copy walk")?
            .rebase(&bases)?;
        Self::extras(circuit.packet_log as usize, schedule, &taken)
    }

    fn extras(m_pkt: usize, schedule: &MaskSchedule, taken: &SlotSet) -> Result<Self, String> {
        let outer_n = schedule.word_len();
        let mut free = (2 * schedule.block_size()..outer_n).filter(|&i| !taken.has(i));
        let mut next = || free.next().ok_or("no space for Recovery pads and helpers");

        let addr_pad_a = next()?;
        let addr_pad_b = next()?;
        let mut addr_pad_frob = [0; FROB_ROUNDS];
        for addr in &mut addr_pad_frob {
            *addr = next()?;
        }
        let helpers = [next()?, next()?, next()?];
        let mut addr_pad_skip = [0usize; SKIP_LANES - 1];
        for slot in &mut addr_pad_skip {
            *slot = next()?;
        }

        let mut addr_pad_sumcheck = Vec::with_capacity(m_pkt);
        for _ in 0..m_pkt {
            let s1 = next()?;
            let s2 = next()?;
            addr_pad_sumcheck.push((s1, s2));
        }

        Ok(Self {
            log_block_size: schedule.total_folds,
            helpers,
            addr_pad_a,
            addr_pad_b,
            addr_pad_frob,
            addr_pad_skip,
            addr_pad_sumcheck,
        })
    }

    pub(crate) fn write_inner_pads(&self, pads: &InnerPads, word_out: &mut [F128]) {
        word_out[self.addr_pad_a] = pads.m_a;
        word_out[self.addr_pad_b] = pads.m_b;
        for i in 0..FROB_ROUNDS {
            word_out[self.addr_pad_frob[i]] = pads.frob[i];
        }
        for u in 0..(SKIP_LANES - 1) {
            word_out[self.addr_pad_skip[u]] = pads.skip[u];
        }
        for (r, &(a1, a2)) in self.addr_pad_sumcheck.iter().enumerate() {
            let (p1, p2) = pads.sumcheck[r];
            word_out[a1] = p1;
            word_out[a2] = p2;
        }
    }
}
