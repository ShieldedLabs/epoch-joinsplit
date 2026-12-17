//! The three fixed stages of the RSM2 outer protocol.
mod claim;
pub(crate) mod encoder;
pub(crate) mod exchange;
pub(crate) mod layout;
mod leaf;
mod opening;
mod probes;
pub(crate) mod protocol;
mod rank;
mod terminal;
use encoder::Encoder;
pub(crate) use layout::{FoldedClaim, LinearClaim, MaskSchedule};

/// Domain for deriving the outer parameter digest. Benchmarks record this
/// alongside the kernel digest and the Recovery wire prefix.
pub const PROTOCOL_DOMAIN: &str = "epoch-ironwood/RSM2/rs/v1";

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

pub const SETUP_BYTES: usize = 0;
pub(crate) const MASK_BITS: u32 = 8;
pub(crate) const LINK_BITS: u32 = 13;

pub const METADATA_BYTES: usize = 400;

#[inline]
fn write_u64_le(buf: &mut [u8; METADATA_BYTES], pos: &mut usize, val: usize) {
    let b = (val as u64).to_le_bytes();
    let p = *pos;
    let mut j = 0;
    while j < 8 {
        buf[p + j] = b[j];
        j += 1;
    }
    *pos = p + 8;
}

pub(crate) fn stage_reserve(s: Stage) -> usize {
    let mut max_fresh = 0usize;
    let mut j = 0usize;
    while j < s.fresh.len() {
        if s.fresh[j] > max_fresh {
            max_fresh = s.fresh[j];
        }
        j += 1;
    }
    s.queries + s.anchors + 2 * max_fresh
}

pub(crate) fn mask_specs() -> [(usize, usize); 3] {
    [
        (STAGES[0].fresh.len(), stage_reserve(STAGES[0])),
        (STAGES[1].fresh.len(), stage_reserve(STAGES[1])),
        (STAGES[2].fresh.len(), stage_reserve(STAGES[2])),
    ]
}

#[inline]
fn write_slice_u64_le(buf: &mut [u8; METADATA_BYTES], pos: &mut usize, vals: &[usize]) {
    let mut j = 0usize;
    while j < vals.len() {
        write_u64_le(buf, pos, vals[j]);
        j += 1;
    }
}

fn write_stage_metadata(out: &mut [u8; METADATA_BYTES], pos: &mut usize, s: Stage) {
    let reserve = stage_reserve(s);
    write_u64_le(out, pos, s.k);
    write_u64_le(out, pos, s.log_n);
    // RSM2 reserves three zero words in each stage descriptor.
    write_slice_u64_le(out, pos, &[0; 3]);
    write_u64_le(out, pos, s.anchors);
    write_u64_le(out, pos, s.fresh.len());
    write_u64_le(out, pos, s.queries);
    write_u64_le(out, pos, s.fold_bits as usize);
    write_u64_le(out, pos, s.query_bits as usize);
    write_u64_le(out, pos, reserve);
    write_slice_u64_le(out, pos, s.fresh);
}

pub(crate) fn metadata_header() -> [u8; METADATA_BYTES] {
    let mut out = [0u8; METADATA_BYTES];
    let mut pos = 0usize;
    write_u64_le(&mut out, &mut pos, WORD_LOG);
    write_u64_le(&mut out, &mut pos, TERMINAL);
    write_u64_le(&mut out, &mut pos, MASK_BITS as usize);
    write_u64_le(&mut out, &mut pos, LINK_BITS as usize);
    write_stage_metadata(&mut out, &mut pos, STAGES[0]);
    write_stage_metadata(&mut out, &mut pos, STAGES[1]);
    write_stage_metadata(&mut out, &mut pos, STAGES[2]);
    out
}

pub(crate) fn setup_digest(bytes: &[u8]) -> Option<[u8; 32]> {
    if bytes.len() != SETUP_BYTES {
        return None;
    }
    let header = metadata_header();
    Some(crate::compression::derive_key_concat(
        PROTOCOL_DOMAIN,
        &header,
        bytes,
    ))
}

/// The public parameters are fixed by the protocol.
pub(crate) struct Key<'a> {
    pub masks: &'a MaskSchedule,
    pub(crate) encoders: [Encoder; 3],
    pub digest: [u8; 32],
}
impl<'a> Key<'a> {
    pub(crate) fn new(bytes: &'a [u8], masks: &'a MaskSchedule) -> Option<Self> {
        let Some(digest) = setup_digest(bytes) else {
            return None;
        };
        #[cfg(feature = "rs-bijective")]
        let digest = if *masks == MaskSchedule::bijective() {
            let counts = MaskSchedule::BIJECTIVE_COUNTS.map(|n| (n as u32).to_le_bytes());
            crate::compression::derive_key_concat(
                "epoch-joinsplit/rs-bijective/v1",
                &digest,
                counts.as_flattened(),
            )
        } else {
            digest
        };
        let encoders = std::array::from_fn(|i| Encoder::new(i as u16, STAGES[i]));
        Some(Self {
            masks,
            encoders,
            digest,
        })
    }
}

fn fold(values: &mut crate::phase_buffer::PhaseBuffer<crate::F128>, r: crate::F128) {
    crate::sumcheck::fold_layer_prefix(values, r, true);
    values.truncate(values.len() / 2);
}

pub(crate) use claim::Application;
pub(crate) use exchange::{Exchange, Wire};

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

    assert_eq!(csv, include_str!("../../benchmarks/codes/rs-schedule.csv"));
}

/// Check the mask counts after each fold of the RS schedule.
/// An odd child needs a matching even child to vary at fixed successor.
#[test]
fn privacy_mask_prefixes() {
    let masks = MaskSchedule::build(WORD_LOG, &mask_specs()).unwrap();

    let counts = [534, 269, 137, 72, 457, 229, 115, 58, 823, 412, 206, 103, 54];

    assert_eq!(masks.total_masks, TERMINAL + counts.iter().sum::<usize>());
    assert_eq!(masks.total_folds, counts.len());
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
