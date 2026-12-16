//! Recovery JoinSplit public statement.

/// One affine unit followed by the 25 little-endian words of the statement.
pub fn public_words(bytes: &[u8; 200]) -> [u64; 26] {
    let mut words = [0; 26];
    words[0] = 1;
    let mut i = 0;
    while i < 25 {
        let mut chunk = [0; 8];
        chunk.copy_from_slice(&bytes[8 * i..8 * i + 8]);
        words[i + 1] = u64::from_le_bytes(chunk);
        i += 1;
    }
    words
}

pub fn parse_public_words(bytes: &[u8]) -> Result<Vec<u64>, String> {
    let statement = bytes
        .try_into()
        .map_err(|_| "Recovery JoinSplit public statement must be 200 bytes")?;
    Ok(public_words(statement).to_vec())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn public_statement_encoding() {
        let bytes: [u8; 200] = std::array::from_fn(|i| i as u8);
        let parsed = parse_public_words(&bytes).unwrap();
        assert_eq!(parsed.len(), 26);
        assert_eq!(parsed[0], 1);
        assert_eq!(parsed[1], 0x0706_0504_0302_0100);
        assert_eq!(parsed[25], 0xc7c6_c5c4_c3c2_c1c0);
        assert!(parse_public_words(&bytes[..199]).is_err());
        assert!(parse_public_words(&[0; 201]).is_err());
    }
}
