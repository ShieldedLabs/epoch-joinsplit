use super::*;
use crate::test_rng::prng_u64;

fn sample_bytes(len: usize) -> Vec<u8> {
    let mut x = 0x9e37_79b9_7f4a_7c15u64;
    (0..len).map(|_| prng_u64(&mut x) as u8).collect()
}

const BATCH: &[u8] = include_bytes!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/tests/fixtures/batch.iwk"
));

/// Loads `len` bytes of `bytes` in `leaf`-byte buffers on a pool of `workers`. A
/// load that never returns fails the test instead of hanging it.
fn load(bytes: &[u8], len: usize, leaf: usize, workers: usize) -> Result<KernelCircuit, String> {
    let bytes = bytes.to_vec();
    let (done, result) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(workers)
            .build()
            .unwrap();
        let _ = done.send(pool.install(|| KernelCircuit::read_from(&bytes[..], len, leaf)));
    });
    result
        .recv_timeout(std::time::Duration::from_secs(120))
        .expect("the loader stopped")
}

/// Compare the stored programs and the matrices and ports they resolve to.
/// Skip lazy caches, which depend on which parts of a layout have been used.
pub(super) fn assert_same_layout(a: &CircuitLayout, b: &CircuitLayout) {
    fn same_encoding<T: serde::Serialize>(a: &T, b: &T) -> bool {
        bincode::serialize(a).unwrap() == bincode::serialize(b).unwrap()
    }

    assert_eq!(a.public_words, b.public_words);
    assert_eq!(a.word_log, b.word_log);
    assert_eq!(a.packet_log, b.packet_log);
    assert_eq!(a.port_log, b.port_log);
    assert_eq!(a.whole_ports, b.whole_ports);
    assert_eq!(a.run_ports, b.run_ports);
    assert_eq!(a.scalar_copy_eq, b.scalar_copy_eq);
    assert_eq!(a.defs.len(), b.defs.len());
    assert!(
        same_encoding(&a.nodes, &b.nodes),
        "invocation layout differs"
    );
    assert!(same_encoding(&a.groups, &b.groups), "chip groups differ");
    assert_eq!(a.group_of_chip, b.group_of_chip);
    assert_eq!(a.extra_copy_shapes, b.extra_copy_shapes);
    for (x, y) in a.defs.iter().zip(&b.defs) {
        assert_eq!(x.name, y.name);
        assert_eq!(x.used_words, y.used_words, "{}", x.name);
        assert_eq!(x.word_stride_log, y.word_stride_log, "{}", x.name);
        assert_eq!(x.packet_log, y.packet_log, "{}", x.name);
        for (left, right) in [
            (&x.local_a, &y.local_a),
            (&x.local_b, &y.local_b),
            (&x.local_c, &y.local_c),
        ] {
            assert!(
                same_encoding(left.compiled(), right.compiled()),
                "compiled matrix mismatch in {}",
                x.name
            );
            assert!(
                left.decode() == right.decode(),
                "matrix mismatch in {}",
                x.name
            );
        }
        assert!(
            same_encoding(x.program.as_ref(), y.program.as_ref()),
            "witness program mismatch in {}",
            x.name
        );
    }
    let run = |r: BitRun| (r.shared_shape, r.word, r.src_bit, r.dst_lane, r.len);
    assert!(
        same_encoding(&a.ports.patterns, &b.ports.patterns),
        "port patterns differ"
    );
    assert!(
        same_encoding(&a.ports.walk, &b.ports.walk),
        "copy traversal differs"
    );
    assert_eq!(a.ports.literal, b.ports.literal);
    match (a.ports.columns(), b.ports.columns()) {
        (Some(left), Some(right)) => {
            assert_eq!(left.len(), right.len());
            for ((x, xs), (y, ys)) in left.zip(right) {
                assert_eq!(x, y);
                assert_eq!(xs.len(), ys.len());
                assert!(xs.pairs().eq(ys.pairs()), "copy column {x:?} differs");
            }
        }
        (None, None) => {}
        _ => panic!("only one layout has copy columns"),
    }
    assert_eq!(a.ports.iter().len(), b.ports.iter().len());
    for (x, y) in a.ports.iter().zip(b.ports.iter()) {
        assert_eq!(x.const_mask, y.const_mask);
        assert_eq!(x.words, y.words);
        assert!(x.runs.iter().map(run).eq(y.runs.iter().map(run)));
    }
}

/// Small buffers put the fixture's definitions across many of them, as the Recovery
/// circuit's are across 1 MiB ones.
#[test]
fn buffered_load_is_the_same_at_every_buffer_size_and_worker_count() {
    let whole = load(BATCH, BATCH.len(), 1 << 20, 1).unwrap();
    assert_eq!(whole.digest(), blake3::hash(BATCH).as_bytes());
    for leaf in [1024, 4096, 1 << 20] {
        for workers in [1, 2, 3, 8] {
            let kernel = load(BATCH, BATCH.len(), leaf, workers).unwrap();
            assert_eq!(kernel.digest(), whole.digest(), "{leaf} {workers}");
            assert_same_layout(whole.layout(), kernel.layout());
        }
    }
}

#[test]
fn reject_input_of_another_length_or_content() {
    let n = BATCH.len();
    let mut longer = BATCH.to_vec();
    longer.push(0);
    let mut altered = BATCH.to_vec();
    altered[0] ^= 1;
    for leaf in [1024, 1 << 20] {
        for workers in [1, 2, 8] {
            let rejected = |bytes: &[u8], len: usize, case: &str| {
                assert!(
                    load(bytes, len, leaf, workers).is_err(),
                    "{case} {leaf} {workers}"
                );
            };
            rejected(&[], 0, "empty");
            rejected(&altered, n, "not IWK1");
            rejected(&BATCH[..n - 1], n - 1, "one byte short");
            rejected(&BATCH[..n / 2], n / 2, "half");
            rejected(&longer, n + 1, "a trailing byte");
            rejected(&longer, n, "a byte past the declared length");
            // The file changed length after its size was taken.
            rejected(BATCH, n - 1, "longer than declared");
            rejected(BATCH, n + 1, "shorter than declared");
            rejected(&BATCH[..n / 2], n, "half of what was declared");
        }
    }
}

#[test]
fn reading_stays_in_the_selected_pool() {
    struct Input<'a> {
        pool: &'a rayon::ThreadPool,
        bytes: &'a [u8],
    }
    impl Read for Input<'_> {
        fn read(&mut self, out: &mut [u8]) -> std::io::Result<usize> {
            assert!(self.pool.current_thread_index().is_some());
            self.bytes.read(out)
        }
    }

    for workers in 1..=10 {
        let pool = crate::composition::build_qos_pool(workers);
        let input = Input {
            pool: &pool,
            bytes: BATCH,
        };
        let kernel = pool
            .install(|| KernelCircuit::read_from(input, BATCH.len(), 1024))
            .unwrap();
        assert_eq!(kernel.digest(), blake3::hash(BATCH).as_bytes());
    }
}

#[test]
fn reject_early_and_trailing_data() {
    const LEAF: usize = 1 << 20;
    let mut not_a_circuit = vec![0; 8 * LEAF];
    not_a_circuit[..4].copy_from_slice(b"IWC2");
    let mut trailing = BATCH.to_vec();
    trailing.resize(8 * LEAF, 0);
    for workers in [1, 2, 8] {
        for leaf in [1024, LEAF] {
            assert!(load(&not_a_circuit, 8 * LEAF, leaf, workers).is_err());
            assert!(load(&trailing, 8 * LEAF, leaf, workers).is_err());
        }
    }
}

#[test]
fn reader_crosses_buffers() {
    let bytes = sample_bytes(4000);
    let tail: Vec<u32> = (10..3998)
        .step_by(4)
        .map(|i| u32::from_le_bytes(bytes[i..i + 4].try_into().unwrap()))
        .collect();
    for size in [1, 2, 3, 4, 5, 7, 1001, 2047, 3999] {
        let mut r = Reader {
            input: Box::new(BufReader::with_capacity(size, &bytes[..])),
            remaining: bytes.len(),
        };
        assert_eq!(r.array::<10>().unwrap(), bytes[..10]);
        let mut got = Vec::new();
        r.extend_u32s(400, &mut got).unwrap();
        r.extend_u32s(597, &mut got).unwrap();
        assert_eq!(r.array::<2>().unwrap(), bytes[3998..]);
        assert!(r.at_end().unwrap());
        assert_eq!(got, tail);
    }
}

#[test]
fn integers_and_length_mismatch() {
    let bytes: Vec<u8> = [0x12345678u32, 42, 91]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
    let mut r = Reader::new(&bytes);
    let mut values = Vec::new();
    r.extend_u32s(3, &mut values).unwrap();
    assert_eq!(values, [0x12345678, 42, 91]);
    assert!(r.at_end().unwrap());
    assert!(r.u8().is_err());

    let word = |bytes: &[u8]| {
        let mut r = Reader::new(bytes);
        r.u32()?;
        if !r.at_end()? {
            return Err("extra".to_string());
        }
        Ok(())
    };
    assert!(word(&[0; 3]).is_err());
    assert!(word(&[0; 5]).is_err());
    assert!(word(&[0; 4]).is_ok());
    let mut values = Vec::new();
    assert!(Reader::new(&[0; 7]).extend_u32s(2, &mut values).is_err());
    assert!(
        Reader::new(&[0; 8])
            .extend_u32s(usize::MAX / 2, &mut values)
            .is_err()
    );
}

#[test]
fn literal_ports_can_mix_runs_words_and_constants() {
    let bytes = [
        3u32, // port count
        9,
        0,
        0,
        0, // constant
        4,
        0,
        2,
        1,
        2,
        1,
        3,
        u32::from_le_bytes([1, 8, 3, 0]), // mixed port
        0,
        0,
        1,
        2,
        0, // whole word
    ]
    .into_iter()
    .flat_map(u32::to_le_bytes)
    .collect::<Vec<_>>();
    let ports = Reader::new(&bytes).ports().unwrap();
    let values = ports
        .range(1..3)
        .map(|p| crate::r1cs::circuit::eval_port(&[1, 2, 7, 10], p))
        .collect::<Vec<_>>();
    assert_eq!(values, [4 ^ 2 ^ 7 ^ (5 << 8), 7]);
}
