use epoch_joinsplit::r1cs::{KernelCircuit, WitnessGenerator};

fn product() -> KernelCircuit {
    KernelCircuit::load(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/product.iwk"
    ))
    .unwrap()
}

#[test]
fn compiled_call_matches_binary_product_and_copy_constraints() {
    let kernel = product();
    let circuit = kernel.layout();
    assert_eq!(
        kernel.digest(),
        blake3::hash(include_bytes!("fixtures/product.iwk")).as_bytes()
    );
    let mut dense = vec![0; circuit.num_words()];
    for xy in 0u8..4 {
        for expected in 0..2 {
            let public = [1, expected];
            kernel.fill(&public, &[xy], &mut dense).unwrap();
            let valid = expected == u64::from(xy == 3);
            assert_eq!(circuit.check_satisfies(&public, &dense).is_ok(), valid);
            if valid {
                let altered = [1, expected ^ 1];
                dense[1] ^= 1;
                let err = circuit.check_satisfies(&altered, &dense).unwrap_err();
                assert!(err.contains("Copy port"), "{err}");
            }
        }
    }
}

#[test]
fn reject_malformed_private_data_and_wrong_storage() {
    let kernel = product();
    let mut values = vec![0; kernel.layout().num_words()];
    for malformed in [&[][..], &[4], &[1, 0]] {
        assert!(kernel.fill(&[1, 0], malformed, &mut values).is_err());
    }
    assert!(kernel.fill(&[1], &[0], &mut values).is_err());
    assert!(kernel.fill(&[1, 0], &[0], &mut []).is_err());
}

#[test]
fn reference_operands_match_each_frame_program_on_arbitrary_inputs() {
    let kernel = KernelCircuit::load("tests/fixtures/batch.iwk").unwrap();
    let c = kernel.layout();
    let mut state = 0x1819_0101_u64;
    let mut witness: Vec<_> = (0..c.num_words())
        .map(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        })
        .collect();
    for unit in [0, 1] {
        witness[0] = unit;
        let mut expected = [(); 3].map(|_| vec![0; c.num_packets()]);
        for g in &c.groups {
            let chip = &c.defs[g.chip_idx];
            let width = chip.packets();
            for i in 0..g.invocations {
                let base = g.word_base + i * chip.word_stride();
                let words = &witness[base..base + chip.used_words];
                let start = g.packet_base + i * width;
                for (side, out) in [&chip.local_a, &chip.local_b, &chip.local_c]
                    .into_iter()
                    .zip(&mut expected)
                {
                    side.forward()
                        .emit(words, unit, &mut out[start..start + width]);
                }
            }
        }
        for parallel in [false, true] {
            let mut got = [(); 3].map(|_| vec![u64::MAX; c.num_packets()]);
            let [a, b, d] = &mut got;
            c.eval_abc_into(&witness, a, b, d, parallel);
            assert_eq!(got, expected);
        }
    }
}
