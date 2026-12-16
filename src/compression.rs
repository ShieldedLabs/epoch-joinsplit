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
    let mut sched = [[0usize; 16]; 7];
    let mut i = 0;
    while i < 16 {
        sched[0][i] = i;
        i += 1;
    }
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

#[inline(always)]
fn g_scalar(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32) {
    s[a] = s[a].wrapping_add(s[b]).wrapping_add(mx);
    s[d] = (s[d] ^ s[a]).rotate_right(16);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_right(12);
    s[a] = s[a].wrapping_add(s[b]).wrapping_add(my);
    s[d] = (s[d] ^ s[a]).rotate_right(8);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_right(7);
}

#[inline(always)]
fn round_scalar(s: &mut [u32; 16], m: &[u32; 16], sch: &[usize; 16]) {
    g_scalar(s, 0, 4, 8, 12, m[sch[0]], m[sch[1]]);
    g_scalar(s, 1, 5, 9, 13, m[sch[2]], m[sch[3]]);
    g_scalar(s, 2, 6, 10, 14, m[sch[4]], m[sch[5]]);
    g_scalar(s, 3, 7, 11, 15, m[sch[6]], m[sch[7]]);
    g_scalar(s, 0, 5, 10, 15, m[sch[8]], m[sch[9]]);
    g_scalar(s, 1, 6, 11, 12, m[sch[10]], m[sch[11]]);
    g_scalar(s, 2, 7, 8, 13, m[sch[12]], m[sch[13]]);
    g_scalar(s, 3, 4, 9, 14, m[sch[14]], m[sch[15]]);
}

#[inline(always)]
fn rounds(cv: &[u32; 8], m: &[u32; 16], counter: u64, block_len: u32, flags: u32) -> [u32; 16] {
    let mut s = [
        cv[0],
        cv[1],
        cv[2],
        cv[3],
        cv[4],
        cv[5],
        cv[6],
        cv[7],
        IV[0],
        IV[1],
        IV[2],
        IV[3],
        counter as u32,
        (counter >> 32) as u32,
        block_len,
        flags,
    ];
    let mut r = 0;
    while r < 7 {
        round_scalar(&mut s, m, &MSG_SCHEDULE[r]);
        r += 1;
    }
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
    let mut out = [0u32; 8];
    let mut i = 0;
    while i < 8 {
        out[i] = s[i] ^ s[i + 8];
        i += 1;
    }
    out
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
    let mut i = 0;
    while i < 8 {
        s[i] ^= s[i + 8];
        s[i + 8] ^= cv[i];
        i += 1;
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
