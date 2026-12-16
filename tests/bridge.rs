use epoch_joinsplit::F128;
#[test]
fn post_inner_draws_match_lean() {
    use epoch_joinsplit::transcript::{ChainedChannel, ProverChannel};
    let mut ch = ChainedChannel::new(std::array::from_fn(|i| {
        if i % 4 == 0 { (i / 4) as u8 } else { 0 }
    }));
    let (_, u) = ch.sample_with_pow(0);
    ch.observe_slice(&[
        F128::new(8 | 9 << 32, 10 | 11 << 32),
        F128::new(12 | 13 << 32, 14 | 15 << 32),
    ]);
    let (_, ad) = ch.sample_vec_with_pow(0, 2);
    let mut bytes = Vec::new();
    for v in [u, ad[0], ad[1]] {
        bytes.extend_from_slice(&v.lo().to_le_bytes());
        bytes.extend_from_slice(&v.hi().to_le_bytes());
    }
    bytes.extend_from_slice(&ch.state());
    let expected: Vec<_> = include_str!("fixtures/bridge.txt")
        .lines()
        .flat_map(|s| s.parse::<u32>().unwrap().to_le_bytes())
        .collect();
    assert_eq!(bytes, expected);
}
