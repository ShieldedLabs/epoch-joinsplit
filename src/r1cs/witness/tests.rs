use super::hints::{eisenstein_split, point_mul};
use super::*;
#[test]
fn blake3_frames_match_compression_and_xof() {
    let mut buf_scalar = vec![0u64; 4 * 256];
    let mut buf_batch = vec![0u64; 4 * 256];
    let mut rng = 0x1357_9BDF_2468_ACE0u64;
    for k in 0..4 {
        for j in 0..14 {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            buf_scalar[k * 256 + j] = rng;
            buf_batch[k * 256 + j] = rng;
        }
        let frame = &mut buf_scalar[k * 256..][..190];
        let input: [u32; 28] = std::array::from_fn(|i| (frame[i / 2] >> (32 * (i % 2))) as u32);
        let expected = crate::compression::compress_xof(
            input[..8].try_into().unwrap(),
            input[8..24].try_into().unwrap(),
            frame[12],
            input[26],
            input[27],
        );
        fill_blake3_compress_xof_words(frame);
        for (i, word) in frame[182..190].iter().enumerate() {
            assert_eq!(
                *word,
                u64::from(expected[2 * i]) | (u64::from(expected[2 * i + 1]) << 32)
            );
        }
        frame[186..].fill(0);
    }
    fill_blake3_compress_4x(&mut buf_batch, [0, 256, 512, 768]);
    assert_eq!(buf_scalar, buf_batch);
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
        let run = |kind: usize, words: bool| {
            let mut w = frame.clone();
            let mut borrow = false;
            match kind {
                0 => write_bus(&mut w, unit, 0, out, &x, words),
                1 => write_products(&mut w, unit, 0, out, &x, &y, words),
                2 => write_sum(&mut w, unit, 0, out, &x, &y, &mask, words),
                _ => borrow = write_difference(&mut w, unit, 0, out, &x, &y, words),
            }
            (w, borrow)
        };
        for kind in 0..4 {
            assert_eq!(
                run(kind, true),
                run(kind, false),
                "kind {kind}, round {round}"
            );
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
