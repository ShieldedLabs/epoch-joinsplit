use super::hints::{eisenstein_split, point_mul};
use super::*;

/// Execute the deployed chip on isolated inputs and read its whole output bus,
/// including digest bits the circuit returns as XOR forms.
fn hash_frame(name: &str, input: &[u64]) -> Vec<u8> {
    let kernel = crate::r1cs::KernelCircuit::load_recovery("circuits/recovery.bin").unwrap();
    let circuit = kernel.layout();
    let idx = circuit
        .nodes
        .frames()
        .position(|n| circuit.defs[n.chip_idx].name == name)
        .unwrap();
    let chip = &circuit.defs[circuit.nodes.frame(idx).chip_idx];
    let mut writer = FrameWriter {
        circuit,
        private: &[],
        unit: 1,
        deferred: Deferral::new(circuit),
    };
    let mut frame = vec![0; chip.used_words];
    frame[..input.len()].copy_from_slice(input);
    writer
        .exec_node(
            Frame {
                base: 0,
                ..writer.frame(idx)
            },
            &mut frame,
        )
        .unwrap();
    let output = &chip.program.output;
    output
        .words(&frame, 0, 1)
        .flat_map(u64::to_le_bytes)
        .collect()
}

#[test]
#[ignore = "requires the packed Recovery circuit"]
fn blake2b_frame_hashes_abc() {
    let mut input = [0u64; 26];
    input[..8].copy_from_slice(&[
        0x6a09_e667_f3bc_c908,
        0xbb67_ae85_84ca_a73b,
        0x3c6e_f372_fe94_f82b,
        0xa54f_f53a_5f1d_36f1,
        0x510e_527f_ade6_82d1,
        0x9b05_688c_2b3e_6c1f,
        0x1f83_d9ab_fb41_bd6b,
        0x5be0_cd19_137e_2179,
    ]);
    input[0] ^= 0x0101_0040;
    input[8] = 0x636261;
    input[24] = 3;
    input[25] = u64::MAX;
    let digest = hash_frame("blake2bCompress", &input);
    assert_eq!(
        digest
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect::<String>(),
        "ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d17d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923"
    );
}

#[test]
#[ignore = "requires the packed Recovery circuit"]
fn blake3_frame_matches_compression() {
    let input: [u64; 14] =
        std::array::from_fn(|i| 0x1357_9BDF_2468_ACE0u64.wrapping_mul(1 + i as u64));
    let words: [u32; 28] = std::array::from_fn(|i| (input[i / 2] >> (32 * (i % 2))) as u32);
    let expected = crate::compression::compress_cv(
        words[..8].try_into().unwrap(),
        words[8..24].try_into().unwrap(),
        input[12],
        words[26],
        words[27],
    );
    assert_eq!(
        hash_frame("blake3Compress", &input),
        expected
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>()
    );
}

/// The word paths of the operand steps against their pin-by-pin paths, on operands in
/// every shape the loader can hand them. Most read only pins below their output, as a
/// circuit's do. The rest read pins anywhere, their own output included: there a bit can
/// wait for an earlier one, and the word path must stand aside.
#[test]
fn word_steps_match_pin_steps() {
    use crate::r1cs::bus::tests::{Stream, bus};
    let mut stream = Stream(0x0DDB_1A5E_5BAD_5EED);
    let mut by_word = 0;
    for round in 0..12_000 {
        let pins: u32 = [200, 600, 2000][round % 3];
        let frame: Vec<u64> = (0..pins.div_ceil(64) + 1).map(|_| stream.next()).collect();
        let unit = stream.next() & 1;
        let len = 1 + stream.below(280.min(pins as usize / 2));
        let below = round % 4 != 0;
        let first = if below { 2 } else { 1 };
        let out = (first + stream.below(pins as usize - len + 2 - first)) as u32;
        let reach = if below { out - 1 } else { pins };
        let x = bus(&mut stream, len, reach);
        // The second operand and the mask may be longer than the first.
        let longer = len + stream.below(3) * stream.below(70);
        let y = bus(&mut stream, longer, reach);
        let mask = match stream.below(3) {
            0 => Bus::from(Vec::<Vec<u32>>::new()),
            _ => {
                let longer = len + stream.below(2) * stream.below(70);
                bus(&mut stream, longer, reach)
            }
        };
        for gate in [
            Gate::Copy(&x),
            Gate::Product(&x, &y),
            Gate::Sum(&x, &y, &mask),
            Gate::Difference(&x, &y),
        ] {
            let mut actual = frame.clone();
            let borrow = gate.write(&mut actual, unit, 0, out);
            // Independent ripple-carry reference, including reads of the bits just written.
            let mut expected = frame.clone();
            let mut carry = false;
            for i in 0..len {
                let read = |bus: &Bus| eval_form(unit, &expected, 0, &bus.form(i));
                let (a, b) = (read(&x), read(&y));
                let bit = match gate {
                    Gate::Copy(_) => a,
                    Gate::Product(..) => a && b,
                    Gate::Sum(..) => {
                        let bit = a ^ b ^ carry;
                        carry = (a && b) || ((a ^ b) && carry);
                        bit ^ (!mask.is_empty() && read(&mask))
                    }
                    Gate::Difference(..) => {
                        let bit = a ^ b ^ carry;
                        carry = (!a && (b || carry)) || (a && b && carry);
                        bit
                    }
                };
                set_pin(&mut expected, 0, out + i as u32, bit);
            }
            assert_eq!(actual, expected, "round {round}");
            assert_eq!(borrow, matches!(gate, Gate::Difference(..)) && carry);
        }
        by_word += usize::from([&x, &y, &mask].iter().all(|bus| apart(bus, out, len)));
    }
    assert!(by_word > 8_000, "only {by_word} rounds took the word paths");
}

#[test]
fn eisenstein_split_is_short_and_satisfies_its_relation() {
    use num_bigint::{BigInt, BigUint};
    let hex = |s: &str| BigUint::parse_bytes(s.as_bytes(), 16).unwrap();
    let q = hex("40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001");
    let lambda = hex("6819a58283e528e511db4d81cf70f5a0fed467d47c033af2aa9d2e050aa0e4f");
    let a = "98231058071186745657228807397848383489"
        .parse::<BigUint>()
        .unwrap();
    let b = "98231058071100081932162823354453065728"
        .parse::<BigUint>()
        .unwrap();
    let (qi, li) = (BigInt::from(q.clone()), BigInt::from(lambda.clone()));
    let mut k = BigUint::from(1u8);
    let mut cases = vec![k.clone(), &q - 1u8, lambda.clone(), &lambda + 1u8, &q >> 1];
    for _ in 0..2000 {
        k = (&k * &lambda + 0x9e3779b97f4a7c15u64) * 3u8 % &q;
        cases.push(k.clone());
    }
    for k in cases {
        let [u1, u2, v1, v2] = eisenstein_split(&a, &b, &k);
        assert!(v1 != BigInt::ZERO || v2 != BigInt::ZERO);
        assert!([&u1, &u2, &v1, &v2].iter().all(|w| w.bits() <= 64), "{k}");
        let residue = (&u1 + &li * &u2 - BigInt::from(k) * (&v1 + &li * &v2)) % &qi;
        assert_eq!(residue, BigInt::ZERO);
    }
    assert_eq!(
        eisenstein_split(&a, &b, &BigUint::ZERO),
        <[BigInt; 4]>::default()
    );
}

#[test]
fn point_mul_matches_the_group_law_on_pallas() {
    use num_bigint::BigUint;
    let hex = |s: &str| BigUint::parse_bytes(s.as_bytes(), 16).unwrap();
    let p = hex("40000000000000000000000000000000224698fc094cf91b992d30ed00000001");
    let q = hex("40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001");
    // (-1, 2) is on y² = x³ + 5.
    let (x, y) = (&p - 1u8, BigUint::from(2u8));
    let on_curve = |x: &BigUint, y: &BigUint| y * y % &p == (x * x * x + 5u8) % &p;
    let zero = (BigUint::ZERO, BigUint::ZERO);
    assert_eq!(
        point_mul(&p, &BigUint::from(1u8), &x, &y),
        (x.clone(), y.clone())
    );
    assert_eq!(point_mul(&p, &q, &x, &y), zero);
    assert_eq!(point_mul(&p, &BigUint::ZERO, &x, &y), zero);
    assert_eq!(point_mul(&p, &(&q - 1u8), &x, &y), (x.clone(), &p - &y));
    // [a][b]P = [ab]P, and [a]P + ... through the scalar field's own structure.
    let (a, b) = (
        hex("1234567890abcdef1234567890abcdef"),
        hex("fedcba9876543210f"),
    );
    let ap = point_mul(&p, &a, &x, &y);
    assert!(on_curve(&ap.0, &ap.1));
    assert_eq!(
        point_mul(&p, &b, &ap.0, &ap.1),
        point_mul(&p, &(&a * &b % &q), &x, &y)
    );
    assert_eq!(point_mul(&p, &(&q + &a), &x, &y), ap);
}

#[test]
fn private_spans_preserve_bits_outside_the_destination() {
    let bytes: Vec<_> = (0..32u8).map(|x| x.wrapping_mul(149)).collect();
    for start in 0..16 {
        for dst in 0..64 {
            for len in [0, 1, 7, 8, 63, 64, 65, 129, 191] {
                let mut actual = [0xaa55_aa55_aa55_aa55u64; 6];
                let mut expected = actual;
                Destination::new(&mut actual, 1, dst as u32 + 1).private(&bytes, start, len);
                for i in 0..len {
                    let pos = dst + i;
                    let bit = (bytes[(start + i) / 8] >> ((start + i) % 8)) & 1;
                    let word = &mut expected[1 + pos / 64];
                    *word = (*word & !(1 << (pos % 64))) | ((bit as u64) << (pos % 64));
                }
                assert_eq!(actual, expected);
            }
        }
    }
}

#[test]
fn assignment_reads_the_original_frame_even_when_pins_overlap() {
    use crate::r1cs::bus::tests::{Stream, bus};
    let mut rng = Stream(0xbc29_3281_a021_2301);
    for len in [1, 63, 64, 65, 129, 512, 513] {
        for source in [
            Bus::Span { first: 1, len },
            bus(&mut rng, len as usize, 768),
        ] {
            let original: [u64; 24] = std::array::from_fn(|_| rng.next());
            for pin in [1, 2, 64, 65, 799] {
                for unit in [0, 1] {
                    let mut expected = original;
                    for (i, form) in source.iter().enumerate() {
                        let bit = eval_form(unit, &original, 2, &form);
                        set_pin(&mut expected, 2, pin + i as u32, bit);
                    }
                    let mut actual = original;
                    Destination::new(&mut actual, 2, pin).assign(unit, &source);
                    assert_eq!(actual, expected, "pin={pin} width={len} unit={unit}");
                }
            }
        }
    }
}
