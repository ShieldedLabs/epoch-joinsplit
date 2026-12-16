use super::*;

#[test]
fn entry_and_initial_share_raw_answers() {
    let mut channel = ChainedChannel::new([9; 32]);
    channel.observe_bytes(&[11; 192]);
    let mut other = channel;
    for (ch, tail) in [(&mut channel, 12), (&mut other, 13)] {
        ch.observe_bytes(&[tail; 16]);
        ch.observe_digest(&[14; 32]);
    }
    let (cv, block) = channel.prepare(0, &mut compress_cv);
    let (same_cv, different) = other.prepare(0, &mut compress_cv);
    assert_eq!(cv, same_cv);
    assert_eq!(block[4..], different[4..]);
    assert_ne!(block, different);

    // Only the first call to each key is logged, including speculative calls.
    let mut log = Vec::new();
    let mut calls = 0;
    let mut ask = |v: [u32; 8], w: [u32; 16], i, len, flags| {
        calls += 1;
        let key = (v, w, i, len, flags);
        if let Some((_, a)) = log.iter().find(|(k, _)| *k == key) {
            return *a;
        }
        let a = compress_xof(&v, &w, i, len, flags);
        log.push((key, a));
        a
    };
    let last = ask(cv, block, 70, 64, FLAGS_FS_SQUEEZE);
    assert_eq!(last, ask(cv, block, 70, 64, FLAGS_FS_SQUEEZE));
    let zero = ask(cv, block, 0, 64, FLAGS_FS_SQUEEZE);
    let mut child = channel;
    child.commit_squeeze(zero[..8].try_into().unwrap());
    let answers = [0x39; 224];
    child.absorb(&answers, &mut |v, w, i, len, flags| {
        ask(*v, *w, i, len, flags)[..8].try_into().unwrap()
    });
    let (v, w) = child.prepare(5, &mut compress_cv);
    let passes = |n| {
        let a = compress_xof(&v, &channel::with_nonce(w, n), 0, 64, FLAGS_FS_SQUEEZE);
        check_pow_words(a[14], a[15], 5)
    };
    let n = (0..65536).find(|&n| passes(n)).unwrap();
    let bad = (0..65536).find(|&n| !passes(n)).unwrap();
    let tagged = channel::with_nonce(w, n);
    // Reach a child continuation before most parent counters or its own tag.
    let early = ask(v, tagged, 1, 64, FLAGS_FS_SQUEEZE);
    let input = cursor::Input { cv, block };
    let mut read = |cv: &[u32; 8], w: &[u32; 16], i, len, flags| ask(*cv, *w, i, len, flags);
    let (next, mut cur) = cursor::Cursor::start(0, &input, &mut read).unwrap();
    let points = cur.read_fields(280, &input, &mut read, F128::new);
    assert_eq!(channel.sample_vec_with_pow(0, 280).1, points);
    assert_eq!(channel.cv, next);
    assert_ne!(other.sample_vec_with_pow(0, 280).1, points);
    channel.observe_bytes(&answers);
    assert_eq!(channel, child);
    let input = cursor::Input {
        cv: v,
        block: tagged,
    };
    let mut read = |cv: &[u32; 8], w: &[u32; 16], i, len, flags| ask(*cv, *w, i, len, flags);
    let (next, mut cur) = cursor::Cursor::start(5, &input, &mut read).unwrap();
    let high = cur.read_fields(14, &input, &mut read, F128::new);
    assert_eq!(
        high[1].hi(),
        u64::from(early[0]) | (u64::from(early[1]) << 32)
    );
    assert_eq!(
        channel.verify_and_sample_vec(bad, 5, 14),
        Err(ChannelError::InvalidPowNonce)
    );
    assert_eq!(channel, child);
    assert_eq!(
        channel.verify_and_sample_vec(u64::MAX, 5, 14),
        Err(ChannelError::NonceOutOfBounds)
    );
    assert_eq!(channel, child);
    assert_eq!(channel.verify_and_sample_vec(n, 5, 14).unwrap(), high);
    assert_eq!(channel.cv, next);
    assert_eq!(calls, 3 + 3 + 1 + 71 + 5);
    assert_eq!(log.len(), 71 + 3 + 5);
    assert_eq!(log[0].0.2, 70);
    assert_eq!(log[5].0, (v, tagged, 1, 64, FLAGS_FS_SQUEEZE));
}

#[test]
fn ten_initial_challenges_match_lean_vector() {
    let mut ch = ChainedChannel::new(std::array::from_fn(|i| (17 * i + 9) as u8));
    let block: [u8; 64] = std::array::from_fn(|i| (31 * i + 7) as u8);
    ch.observe_bytes(&block);
    let fields = ch.verify_and_sample_vec(0, 0, 10).unwrap();
    let state = ch.state();
    let actual = state
        .chunks_exact(16)
        .map(|s| u128::from_le_bytes(s.try_into().unwrap()))
        .chain(
            fields
                .iter()
                .map(|s| (u128::from(s.hi()) << 64) | u128::from(s.lo())),
        );
    let expected = include_str!("../../tests/counter_xof_untagged_fields.txt")
        .lines()
        .map(|s| s.parse::<u128>().unwrap());
    assert!(actual.eq(expected));
}

#[test]
fn tagged_ten_initial_challenges_match_lean_vector() {
    let mut ch = ChainedChannel::new(std::array::from_fn(|i| (17 * i + 9) as u8));
    let mut expected = include_str!("../../tests/counter_xof_tagged_fields.txt")
        .lines()
        .map(|line| line.parse::<u128>().unwrap());
    let mut prover = ch;
    let (nonce, _) = prover.sample_vec_with_pow(4, 10);
    assert_eq!(expected.next(), Some(u128::from(nonce)));
    let fields = ch.verify_and_sample_vec(nonce, 4, 10).unwrap();
    let state = ch.state();
    let actual = state
        .chunks_exact(16)
        .map(|s| u128::from_le_bytes(s.try_into().unwrap()))
        .chain(
            fields
                .iter()
                .map(|s| (u128::from(s.hi()) << 64) | u128::from(s.lo())),
        );
    assert!(actual.eq(expected));
}

#[test]
fn tagged_opening_positions_match_lean_vector() {
    let mut ch = ChainedChannel::new(std::array::from_fn(|i| (17 * i + 9) as u8));
    let mut vector = include_str!("../../tests/counter_xof_tagged_openings.txt")
        .lines()
        .map(|line| line.parse::<u64>().unwrap());
    let nonce = vector.next().unwrap();
    let candidates: Vec<_> = vector.collect();
    assert_eq!(candidates.len(), 64);

    let (cv, mut block) = ch.prepare(20, &mut compress_cv);
    block[14] = nonce as u32;
    block[15] = (nonce >> 32) as u32;
    let mut cursor = XofCursor::start(cv, block, 20).unwrap();
    for &expected in &candidates {
        assert_eq!(
            cursor.cursor.read(&cursor.input, &mut compress_xof) & ((1 << 18) - 1),
            expected
        );
    }

    // Two production widths, plus a small domain to exercise repeated positions.
    for (log_n, count, work) in [(18, 22, 18), (17, 11, 18), (5, 20, 18)] {
        let mut expected = std::collections::BTreeSet::new();
        for &candidate in &candidates {
            expected.insert((candidate as usize) & ((1 << log_n) - 1));
            if expected.len() == count {
                break;
            }
        }
        assert_eq!(expected.len(), count);
        let queries = ch
            .clone()
            .verify_from_nonce(nonce, work, 1 << 32, |xof| xof.read_positions(log_n, count))
            .unwrap();
        assert_eq!(queries, expected.into_iter().collect::<Vec<_>>());
    }
}

#[test]
fn test_chained_channel_replay_pow_and_neon_determinism() {
    let seed = ChainedChannel::seed_from_parts(&[b"ironwood/test/v1"]);
    let mut p = ChainedChannel::new(seed);
    let mut v = ChainedChannel::new(seed);

    let msgs: Vec<F128> = (0..11)
        .map(|i| F128::new(i * 0x1234_5678 + 1, i * 0x9abc_def0 + 3))
        .collect();
    p.observe_slice(&msgs);
    v.observe_slice(&msgs);

    let (n1, c1) = p.sample_vec_with_pow(10, 5);
    let vc1 = v.verify_and_sample_vec(n1, 10, 5).unwrap();
    assert_eq!(c1, vc1);
    assert_eq!(p.state(), v.state());

    // Test parallel deterministic PoW (`pow_bits = 15`) matches single-thread lowest nonce:
    let snapshot = p;
    let pool_1 = rayon::ThreadPoolBuilder::new()
        .num_threads(1)
        .build()
        .unwrap();
    let pool_4 = rayon::ThreadPoolBuilder::new()
        .num_threads(4)
        .build()
        .unwrap();
    let sample = |xof: &mut XofCursor| xof.read_positions(14, 37);
    let grind = || {
        snapshot
            .clone()
            .grind_from_nonce(15, 0, 1 << 24, sample)
            .unwrap()
    };
    let (n_1t, q_1t) = pool_1.install(grind);
    let (n_4t, q_4t) = pool_4.install(grind);
    assert_eq!(n_1t, n_4t);
    assert_eq!(q_1t, q_4t);
    assert_eq!(q_1t.len(), 37);
    for w in q_1t.windows(2) {
        assert!(w[0] < w[1], "queries must be strictly sorted and distinct");
    }

    let mut v2 = snapshot;
    let vq = v2.verify_from_nonce(n_1t, 15, 1 << 24, sample).unwrap();
    assert_eq!(vq, q_1t);
    assert!(
        snapshot
            .clone()
            .verify_from_nonce(n_1t.wrapping_add(1), 15, 1 << 24, sample)
            .is_err()
    );
}

#[test]
fn untagged_field_trial_and_filters() {
    let mut start = ChainedChannel::new([41; 32]);
    start.observe_bytes(&[83; 64]);
    for count in [0, 1, 2, 3, 14, 280, 3309] {
        let mut old = start;
        let (_, expected) = old
            .grind_from_nonce(0, 0, 1, |stream| Some(stream.read_f128_vec(count)))
            .unwrap();
        let mut new = start;
        assert!(
            new.sample_filtered_vec_with_pow(0, 0, count, |_| true)
                .is_none()
        );
        assert!(
            new.sample_filtered_vec_with_pow(0, 1, count, |_| false)
                .is_none()
        );
        assert_eq!(new, start);
        assert_eq!(new.sample_vec_with_pow(0, count), (0, expected));
        assert_eq!(new, old);
    }
}
