//! Domain-separated BLAKE3 XOF streams for per-proof blinding.
use super::field::F128;

pub struct BlindingStream {
    reader: blake3::OutputReader,
    block: [u8; 1024],
    offset: usize,
}

impl BlindingStream {
    pub fn inner(seed: &[u8; 32]) -> Self {
        Self::new("ironwood/inner-pads/v1", seed)
    }

    pub(crate) fn helpers(seed: &[u8; 32]) -> Self {
        Self::new("epoch-ironwood/linear/helpers/v1", seed)
    }

    pub fn outer(seed: &[u8; 32]) -> Self {
        Self::new("ironwood/outer-masks/v1", seed)
    }

    fn new(domain: &'static str, seed: &[u8; 32]) -> Self {
        let reader = blake3::Hasher::new_derive_key(domain)
            .update(seed)
            .finalize_xof();
        Self {
            reader,
            block: [0; 1024],
            offset: 1024,
        }
    }

    pub fn next_field(&mut self) -> F128 {
        if self.offset == self.block.len() {
            self.reader.fill(&mut self.block);
            self.offset = 0;
        }
        let bytes = &self.block[self.offset..self.offset + 16];
        self.offset += 16;
        F128::new(
            u64::from_le_bytes(bytes[..8].try_into().unwrap()),
            u64::from_le_bytes(bytes[8..].try_into().unwrap()),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn streams_match_their_domains_across_refills() {
        let seed = [0x52; 32];
        for (domain, mut stream) in [
            ("ironwood/inner-pads/v1", BlindingStream::inner(&seed)),
            ("ironwood/outer-masks/v1", BlindingStream::outer(&seed)),
            (
                "epoch-ironwood/linear/helpers/v1",
                BlindingStream::helpers(&seed),
            ),
        ] {
            let mut expected = [0; 1040];
            blake3::Hasher::new_derive_key(domain)
                .update(&seed)
                .finalize_xof()
                .fill(&mut expected);
            for bytes in expected.chunks_exact(16) {
                let field = stream.next_field();
                assert_eq!(field.lo().to_le_bytes(), &bytes[..8]);
                assert_eq!(field.hi().to_le_bytes(), &bytes[8..]);
            }
        }
    }
}
