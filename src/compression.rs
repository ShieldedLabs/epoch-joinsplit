//! Raw BLAKE3 compression shared by the transcript and Merkle commitments.
//! Each caller owns its domain flags, counters and byte encoding.

#[cfg(target_arch = "aarch64")]
pub(crate) mod arm;

pub(crate) const IV: [u32; 8] = [
    0x6A09_E667,
    0xBB67_AE85,
    0x3C6E_F372,
    0xA54F_F53A,
    0x510E_527F,
    0x9B05_688C,
    0x1F83_D9AB,
    0x5BE0_CD19,
];

const MSG_PERMUTATION: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];

pub(crate) const MSG_SCHEDULE: [[usize; 16]; 7] = {
    let mut sched = [[0; 16]; 7];
    sched[0] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];
    let mut r = 1;
    while r < 7 {
        let mut j = 0;
        while j < 16 {
            sched[r][j] = sched[r - 1][MSG_PERMUTATION[j]];
            j += 1;
        }
        r += 1;
    }
    sched
};

// BLAKE3 applies G to four independent columns, then four diagonals.
const COLUMNS: [[usize; 4]; 4] = [[0, 4, 8, 12], [1, 5, 9, 13], [2, 6, 10, 14], [3, 7, 11, 15]];
const DIAGONALS: [[usize; 4]; 4] = [[0, 5, 10, 15], [1, 6, 11, 12], [2, 7, 8, 13], [3, 4, 9, 14]];

// Static indices keep the compression state in registers on both paths.
#[inline(always)]
fn groups(lanes: [[usize; 4]; 4], mut step: impl FnMut([usize; 4])) {
    step(lanes[0]);
    step(lanes[1]);
    step(lanes[2]);
    step(lanes[3]);
}

#[inline(always)]
fn round_scalar(s: &mut [u32; 16], m: &[u32; 16], sch: &[usize; 16]) {
    let mut half = |lanes, base: usize| {
        groups(
            lanes,
            #[inline(always)]
            |[a, b, c, d]| {
                let i = base + 2 * a;
                let [x, y] = [sch[i], sch[i + 1]];
                s[a] = s[a].wrapping_add(s[b]).wrapping_add(m[x]);
                s[d] = (s[d] ^ s[a]).rotate_right(16);
                s[c] = s[c].wrapping_add(s[d]);
                s[b] = (s[b] ^ s[c]).rotate_right(12);
                s[a] = s[a].wrapping_add(s[b]).wrapping_add(m[y]);
                s[d] = (s[d] ^ s[a]).rotate_right(8);
                s[c] = s[c].wrapping_add(s[d]);
                s[b] = (s[b] ^ s[c]).rotate_right(7);
            },
        )
    };
    half(COLUMNS, 0);
    half(DIAGONALS, 8);
}

// Constant message indices let the compiler fold every permutation.
#[inline(always)]
fn schedule(mut apply: impl FnMut(&[usize; 16])) {
    apply(&MSG_SCHEDULE[0]);
    apply(&MSG_SCHEDULE[1]);
    apply(&MSG_SCHEDULE[2]);
    apply(&MSG_SCHEDULE[3]);
    apply(&MSG_SCHEDULE[4]);
    apply(&MSG_SCHEDULE[5]);
    apply(&MSG_SCHEDULE[6]);
}

#[inline(always)]
fn rounds(cv: &[u32; 8], m: &[u32; 16], counter: u64, block_len: u32, flags: u32) -> [u32; 16] {
    let mut s = [0; 16];
    s[..8].copy_from_slice(cv);
    s[8..12].copy_from_slice(&IV[..4]);
    s[12..].copy_from_slice(&[counter as u32, (counter >> 32) as u32, block_len, flags]);
    schedule(
        #[inline(always)]
        |p| round_scalar(&mut s, m, p),
    );
    s
}

/// Chaining value for a non-output block.
#[inline(always)]
pub fn compress_cv(
    cv: &[u32; 8],
    m: &[u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u32; 8] {
    let s = rounds(cv, m, counter, block_len, flags);
    std::array::from_fn(|i| s[i] ^ s[i + 8])
}

/// All sixteen output words for the transcript's counter-mode XOF.
#[inline(always)]
pub fn compress_xof(
    cv: &[u32; 8],
    m: &[u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u32; 16] {
    let mut s = rounds(cv, m, counter, block_len, flags);
    for i in 0..8 {
        s[i] ^= s[i + 8];
        s[i + 8] ^= cv[i];
    }
    s
}

/// Standard 32-byte BLAKE3 hash of an arbitrary byte slice.
pub fn hash_bytes(data: &[u8]) -> [u8; 32] {
    *blake3::hash(data).as_bytes()
}

/// Standard 32-byte BLAKE3 `derive_key` digest of `prefix || data` under `context`.
pub fn derive_key_concat(context: &str, prefix: &[u8], data: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new_derive_key(context);
    h.update(prefix);
    h.update(data);
    *h.finalize().as_bytes()
}

/// Raw 7-round BLAKE3 compression oracle shared across Fiat–Shamir and Merkle verification.
pub trait CompressionOracle {
    fn compress_cv(
        &mut self,
        cv: &[u32; 8],
        m: &[u32; 16],
        counter: u64,
        block_len: u32,
        flags: u32,
    ) -> [u32; 8];

    fn compress_xof(
        &mut self,
        cv: &[u32; 8],
        m: &[u32; 16],
        counter: u64,
        block_len: u32,
        flags: u32,
    ) -> [u32; 16];
}

/// Concrete 7-round BLAKE3 compression oracle.
#[derive(Clone, Copy, Debug, Default)]
pub struct Blake3Compression;

impl CompressionOracle for Blake3Compression {
    #[inline(always)]
    fn compress_cv(
        &mut self,
        cv: &[u32; 8],
        m: &[u32; 16],
        counter: u64,
        block_len: u32,
        flags: u32,
    ) -> [u32; 8] {
        compress_cv(cv, m, counter, block_len, flags)
    }

    #[inline(always)]
    fn compress_xof(
        &mut self,
        cv: &[u32; 8],
        m: &[u32; 16],
        counter: u64,
        block_len: u32,
        flags: u32,
    ) -> [u32; 16] {
        compress_xof(cv, m, counter, block_len, flags)
    }
}
