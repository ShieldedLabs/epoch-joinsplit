//! The three fixed stages of the Recovery outer protocol.
mod claim;
pub(crate) mod encoder;
pub(crate) mod exchange;
pub(crate) mod layout;
mod leaf;
mod opening;
#[cfg(test)]
mod privacy_audit;
mod probes;
mod protocol;
mod shear;
mod terminal;
use encoder::Encoder;
pub(crate) use layout::{LinearClaim, MaskSchedule};

/// Domain for deriving the outer parameter digest. Benchmarks record this
/// alongside the kernel digest and the Recovery wire prefix.
pub const PROTOCOL_DOMAIN: &str = "epoch-joinsplit/rs-shear/v1";

pub const WORD_LOG: usize = 20;
pub const WORD_LEN: usize = 1 << WORD_LOG;
pub const TERMINAL: usize = 128;

#[inline]
pub(crate) const fn floor_log2(mut n: usize) -> usize {
    assert!(n > 0);
    let mut k = 0usize;
    while n > 1 {
        n >>= 1;
        k += 1;
    }
    k
}

/// Entries are inherited for exactly this stage. Each fresh count denotes
/// full suffix points, with two endpoints per point.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Stage {
    pub k: usize,
    pub log_n: usize,
    pub anchors: usize,
    pub fresh: &'static [usize],
    pub queries: usize,
    pub fold_bits: u32,
    pub query_bits: u32,
}
impl Stage {
    pub const fn width(self) -> usize {
        1 << self.fresh.len()
    }
    pub const fn n(self) -> usize {
        1 << self.log_n
    }
    pub const fn dim(self) -> usize {
        floor_log2(self.k) + self.fresh.len()
    }
    pub fn ood_fields(self) -> usize {
        (1 + self.fresh.len()) * self.anchors + 2 * self.fresh.iter().sum::<usize>()
    }
}

// Ordinary RS, with the 134-agreement interpolation exit.

pub const STAGES: [Stage; 3] = [
    Stage {
        k: 65536,
        log_n: 20,
        anchors: 2,
        fresh: &[4; 4],
        queries: 56,
        fold_bits: 12,
        query_bits: 18,
    },
    Stage {
        k: 4096,
        log_n: 18,
        anchors: 2,
        fresh: &[4; 4],
        queries: 38,
        fold_bits: 12,
        query_bits: 18,
    },
    Stage {
        k: 128,
        log_n: 17,
        anchors: 27,
        fresh: &[3, 3, 3, 3, 5],
        queries: 11,
        fold_bits: 15,
        query_bits: 18,
    },
];

// High coordinates beyond the local mask prefix, by stage. Projection
// only drops low coordinates. See Review/RSM4/Suffix.lean.
const MASK_SUFFIX: [usize; 3] = [9, 5, 2];

pub(crate) const MASK_BITS: u32 = 8;
pub(crate) const LINK_BITS: u32 = 13;

pub const METADATA_BYTES: usize = 400;

// Serialize the fixed stage descriptors. The capacity word is part
// of the stage encoding. The actual mask prefixes are bound separately.
fn metadata_header() -> [u8; METADATA_BYTES] {
    let mut out = [0u8; METADATA_BYTES];
    let mut words = out.chunks_exact_mut(8);
    let mut put = |n: usize| {
        words
            .next()
            .unwrap()
            .copy_from_slice(&(n as u64).to_le_bytes())
    };
    for n in [WORD_LOG, TERMINAL, MASK_BITS as usize, LINK_BITS as usize] {
        put(n);
    }
    for s in STAGES {
        let capacity = s.queries + s.anchors + 2 * s.fresh.iter().max().unwrap();
        for n in [
            s.k,
            s.log_n,
            0,
            0,
            0,
            s.anchors,
            s.fresh.len(),
            s.queries,
            s.fold_bits as usize,
            s.query_bits as usize,
            capacity,
        ] {
            put(n);
        }
        for &n in s.fresh {
            put(n);
        }
    }
    assert_eq!(words.len(), 0);
    out
}

pub(crate) fn parameter_digest() -> [u8; 32] {
    let digest = crate::compression::derive_key_concat(
        "epoch-joinsplit/RSM4/rs/v1",
        &metadata_header(),
        &[],
    );
    let counts = MaskSchedule::COUNTS.map(|n| (n as u32).to_le_bytes());
    crate::compression::derive_key_concat(PROTOCOL_DOMAIN, &digest, counts.as_flattened())
}

/// The public parameters are fixed by the protocol.
pub(crate) struct Key<'a> {
    pub masks: &'a MaskSchedule,
    pub(crate) encoders: [Encoder; 3],
}
impl<'a> Key<'a> {
    pub(crate) fn new(masks: &'a MaskSchedule) -> Self {
        let encoders = std::array::from_fn(|i| Encoder::new(i as u16, STAGES[i]));
        Self { masks, encoders }
    }
}

fn fold(values: &mut crate::phase_buffer::PhaseBuffer<crate::F128>, r: crate::F128) {
    crate::sumcheck::fold_layer_prefix(values, r, true);
    values.truncate(values.len() / 2);
}

pub(crate) use exchange::Exchange;

#[test]
fn schedule_matches_search() {
    use std::fmt::Write;
    let mut csv = String::from("k,log_n,anchors,fresh,queries,fold_bits,query_bits\n");
    let mut len = WORD_LEN;
    for s in STAGES {
        assert_eq!(len, s.width() * s.k);
        len = s.k;
        let fresh = s
            .fresh
            .iter()
            .map(usize::to_string)
            .collect::<Vec<_>>()
            .join("/");
        writeln!(
            csv,
            "{},{},{},{fresh},{},{},{}",
            s.k, s.log_n, s.anchors, s.queries, s.fold_bits, s.query_bits
        )
        .unwrap();
    }
    assert_eq!(len, TERMINAL);

    assert_eq!(csv, include_str!("../../benchmarks/codes/schedule.csv"));
}

/// Check the mask counts after each fold of the RS schedule.
/// An odd child needs a matching even child to vary at fixed successor.
#[test]
fn privacy_mask_prefixes() {
    let masks = MaskSchedule::build();
    let counts = MaskSchedule::COUNTS;
    assert_eq!(masks.total_masks, TERMINAL + counts.iter().sum::<usize>());
    assert_eq!(masks.total_folds, counts.len());
    let mut depth = 0;
    let mut checks = 0;
    for (stage, width) in STAGES.into_iter().zip(MASK_SUFFIX) {
        checks += (stage.anchors + stage.fresh.iter().sum::<usize>()) * width;
        for i in 0..stage.fresh.len() {
            let bits = counts[depth].next_power_of_two().ilog2() as usize;
            assert!(stage.dim() - i - 1 - bits <= width);
            depth += 1;
        }
    }
    assert_eq!(checks, 340);
    for (depth, count) in counts.into_iter().enumerate() {
        for pair in 0..WORD_LEN >> (depth + 1) {
            let left = (2 * pair) << depth;
            let right = left + (1 << depth);
            assert_eq!(masks.is_marked(right), pair < count);
            if pair < count {
                assert!(masks.is_marked(left));
            }
        }
    }
    for i in 0..TERMINAL {
        assert!(masks.is_marked(i << masks.total_folds));
    }
}
