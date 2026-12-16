//! Shared fixed-width scalar, digest and nonce codec.
use crate::{F128, commitment::merkle::Digest};
#[inline]
pub const fn pow_nonce_bytes(pow_bits: u32, max_nonce: u64) -> usize {
    if pow_bits == 0 {
        return 0;
    }
    if max_nonce <= (1u64 << 16) || pow_bits <= 9 {
        2
    } else if max_nonce <= (1u64 << 32) || pow_bits <= 25 {
        4
    } else {
        8
    }
}

#[inline]
pub fn push_f128(buf: &mut Vec<u8>, v: F128) {
    buf.extend_from_slice(&v.lo().to_le_bytes());
    buf.extend_from_slice(&v.hi().to_le_bytes());
}

#[inline]
pub fn push_nonce(buf: &mut Vec<u8>, nonce: u64, width: usize) -> Result<(), String> {
    match width {
        0 => {
            if nonce != 0 {
                return Err("nonzero nonce for 0-byte PoW slot".into());
            }
        }
        2 => {
            let v = u16::try_from(nonce).map_err(|_| "nonce overflowed u16 wire slot")?;
            buf.extend_from_slice(&v.to_le_bytes());
        }
        4 => {
            let v = u32::try_from(nonce).map_err(|_| "nonce overflowed u32 wire slot")?;
            buf.extend_from_slice(&v.to_le_bytes());
        }
        8 => buf.extend_from_slice(&nonce.to_le_bytes()),
        _ => unreachable!(),
    }
    Ok(())
}

/// Zero-copy fixed-width binary proof reader with strict trailing-byte checking.
pub struct WireReader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> WireReader<'a> {
    #[inline]
    pub fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    #[inline]
    pub fn take(&mut self, n: usize) -> Result<&'a [u8], &'static str> {
        if n > self.bytes.len() - self.pos {
            return Err("unexpected EOF in proof");
        }
        let s = &self.bytes[self.pos..self.pos + n];
        self.pos += n;
        Ok(s)
    }

    #[inline]
    pub fn read_u16(&mut self) -> Result<u16, &'static str> {
        Ok(u16::from_le_bytes(self.take(2)?.try_into().unwrap()))
    }

    #[inline]
    pub fn read_f128(&mut self) -> Result<F128, &'static str> {
        let s = self.take(16)?;
        Ok(field_at(s, 0))
    }

    /// All remaining complete digest slots, possibly including later messages.
    pub(crate) fn digest_window(&self) -> &'a [Digest] {
        self.bytes[self.pos..].as_chunks::<32>().0
    }

    /// Copy all remaining complete 32-byte digest slots starting at `self.pos`.
    pub(crate) fn collect_digest_window(&self) -> Vec<Digest> {
        collect_digests_from(self.bytes, self.pos)
    }

    pub(crate) fn advance_digests(&mut self, count: usize) -> bool {
        if count > (self.bytes.len() - self.pos) / 32 {
            return false;
        }
        self.pos += count * 32;
        true
    }

    #[inline]
    pub fn read_digest(&mut self) -> Result<Digest, &'static str> {
        Ok(self.take(32)?.try_into().unwrap())
    }

    #[inline]
    pub fn read_nonce(&mut self, width: usize) -> Result<u64, &'static str> {
        match width {
            0 => Ok(0),
            2 => Ok(self.read_u16()? as u64),
            4 => Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()) as u64),
            8 => Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap())),
            _ => unreachable!(),
        }
    }

    #[inline]
    pub fn finish(&self) -> Result<(), &'static str> {
        if self.pos == self.bytes.len() {
            Ok(())
        } else {
            Err("trailing bytes in proof")
        }
    }
}

#[inline]
fn limb_at(bytes: &[u8], offset: usize) -> u64 {
    let mut chunk = [0; 8];
    chunk.copy_from_slice(&bytes[offset..offset + 8]);
    u64::from_le_bytes(chunk)
}

#[inline]
fn field_at(bytes: &[u8], offset: usize) -> F128 {
    F128::new(limb_at(bytes, offset), limb_at(bytes, offset + 8))
}

#[inline]
fn digest_at(bytes: &[u8], offset: usize) -> Digest {
    let mut out = [0u8; 32];
    let mut j = 0usize;
    while j < 32 {
        out[j] = bytes[offset + j];
        j += 1;
    }
    out
}

pub(crate) fn collect_digests_from(bytes: &[u8], pos: usize) -> Vec<Digest> {
    let count = (bytes.len() - pos) / 32;
    let mut out = Vec::with_capacity(count);
    let mut i = 0usize;
    let mut offset = pos;
    while i < count {
        out.push(digest_at(bytes, offset));
        offset += 32;
        i += 1;
    }
    out
}

/// Decode one complete field message. A short message leaves both the
/// reader and the destination untouched.
pub(crate) fn read_fields(reader: &mut WireReader<'_>, out: &mut [F128]) -> bool {
    let mut offset = reader.pos;
    if out.len() > (reader.bytes.len() - offset) / 16 {
        return false;
    }
    let mut i = 0;
    while i < out.len() {
        out[i] = field_at(reader.bytes, offset);
        offset += 16;
        i += 1;
    }
    reader.pos = offset;
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn field_message_is_little_endian_and_atomic() {
        let bytes: Vec<u8> = (0..40).collect();
        for end in 3..=bytes.len() {
            let mut reader = WireReader::new(&bytes[..end]);
            reader.take(3).unwrap();
            let mut fields = [F128::ONE; 2];
            let enough = end >= 35;
            assert_eq!(read_fields(&mut reader, &mut fields), enough);
            if enough {
                assert_eq!(fields[0], F128::new(0x0a09080706050403, 0x1211100f0e0d0c0b));
                assert_eq!(fields[1], F128::new(0x1a19181716151413, 0x2221201f1e1d1c1b));
                assert_eq!(reader.pos, 35);
            } else {
                assert_eq!(fields, [F128::ONE; 2]);
                assert_eq!(reader.pos, 3);
            }
            let pos = reader.pos;
            assert!(read_fields(&mut reader, &mut []));
            assert_eq!(reader.pos, pos);
        }
    }
}
