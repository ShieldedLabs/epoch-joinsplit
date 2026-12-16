//! Arbitrary-precision arithmetic hints for scalar decomposition and point multiplication.

/// `a + bω` in `Z[ω]`, with `ω² = -1 - ω`.
type Eisenstein = (num_bigint::BigInt, num_bigint::BigInt);

fn eisenstein_mul(x: &Eisenstein, y: &Eisenstein) -> Eisenstein {
    let bd = &x.1 * &y.1;
    (&x.0 * &y.0 - &bd, &x.0 * &y.1 + &x.1 * &y.0 - bd)
}

/// Short (u1, u2, v1, v2) with u1 + u2 ω ≡ k (v1 + v2 ω) modulo π = a - bω, from the
/// remainders and cofactors of Euclid on (π, k). Returns zeros for k ≡ 0. The caller
/// constrains the result; nothing here is trusted.
pub(super) fn eisenstein_split(
    a: &num_bigint::BigUint,
    b: &num_bigint::BigUint,
    k: &num_bigint::BigUint,
) -> [num_bigint::BigInt; 4] {
    use num_bigint::{BigInt, Sign};
    let int = |x: &num_bigint::BigUint| BigInt::from(x.clone());
    let zero = || (BigInt::ZERO, BigInt::ZERO);
    let (mut r0, mut r1) = ((int(a), -int(b)), (int(k), BigInt::ZERO));
    let (mut t0, mut t1) = (zero(), (BigInt::from(1u8), BigInt::ZERO));
    let mut best: Option<(u64, [BigInt; 4])> = None;
    while r1 != zero() {
        let size = [&r1.0, &r1.1, &t1.0, &t1.1]
            .map(BigInt::bits)
            .into_iter()
            .max();
        let size = size.unwrap_or(0);
        if t1 != zero() && best.as_ref().is_none_or(|(least, _)| size < *least) {
            best = Some((
                size,
                [r1.0.clone(), r1.1.clone(), t1.0.clone(), t1.1.clone()],
            ));
        }
        // Divide by r1: multiply by its conjugate and round each coordinate of the
        // quotient to the nearest integer.
        let norm = &r1.0 * &r1.0 - &r1.0 * &r1.1 + &r1.1 * &r1.1;
        let scaled = eisenstein_mul(&r0, &(&r1.0 - &r1.1, -&r1.1));
        let round = |c: &BigInt| {
            let (n, d): (BigInt, BigInt) = (c * 2 + &norm, &norm * 2);
            let (q, r): (BigInt, BigInt) = (&n / &d, &n % &d);
            if r.sign() == Sign::Minus { q - 1 } else { q }
        };
        let quotient = (round(&scaled.0), round(&scaled.1));
        let step = |x: &Eisenstein, y: &Eisenstein| {
            let p = eisenstein_mul(&quotient, y);
            (&x.0 - p.0, &x.1 - p.1)
        };
        let (r2, t2) = (step(&r0, &r1), step(&t0, &t1));
        (r0, r1, t0, t1) = (r1, r2, t1, t2);
    }
    best.map(|(_, split)| split).unwrap_or_default()
}

/// `[k](x, y)` on `y² = x³ + b` over the prime field p, in Jacobian coordinates. The
/// identity is (0, 0) on input and output.
pub(super) fn point_mul(
    p: &num_bigint::BigUint,
    k: &num_bigint::BigUint,
    x: &num_bigint::BigUint,
    y: &num_bigint::BigUint,
) -> (num_bigint::BigUint, num_bigint::BigUint) {
    use num_bigint::BigUint;
    type Point = Option<[BigUint; 3]>;
    let zero = BigUint::ZERO;
    if (x == &zero && y == &zero) || k == &zero {
        return (zero.clone(), zero);
    }
    let sub = |a: &BigUint, b: &BigUint| (a + p - b % p) % p;
    let mul = |a: &BigUint, b: &BigUint| a * b % p;
    let double = |point: &Point| -> Point {
        let [x, y, z] = point.as_ref()?;
        if y == &zero {
            return None;
        }
        let (a, b) = (mul(x, x), mul(y, y));
        let c = mul(&b, &b);
        let xb = x + &b;
        let d = sub(&sub(&mul(&xb, &xb), &a), &c) * 2u8 % p;
        let e = &a * 3u8 % p;
        let x3 = sub(&mul(&e, &e), &(&d * 2u8));
        let y3 = sub(&mul(&e, &sub(&d, &x3)), &(&c * 8u8));
        Some([x3, y3, mul(y, z) * 2u8 % p])
    };
    let add = |point: &Point| -> Point {
        let Some([x1, y1, z1]) = point.as_ref() else {
            return Some([x.clone(), y.clone(), BigUint::from(1u8)]);
        };
        let zz = mul(z1, z1);
        let h = sub(&mul(x, &zz), x1);
        let r = sub(&mul(y, &mul(z1, &zz)), y1);
        if h == zero {
            return if r == zero { double(point) } else { None };
        }
        let hh = mul(&h, &h);
        let hhh = mul(&h, &hh);
        let v = mul(x1, &hh);
        let x3 = sub(&sub(&mul(&r, &r), &hhh), &(&v * 2u8));
        let y3 = sub(&mul(&r, &sub(&v, &x3)), &mul(y1, &hhh));
        Some([x3, y3, mul(z1, &h)])
    };
    let mut acc: Point = None;
    for i in (0..k.bits()).rev() {
        acc = double(&acc);
        if k.bit(i) {
            acc = add(&acc);
        }
    }
    let Some([x, y, z]) = acc else {
        return (zero.clone(), zero);
    };
    let inverse = z.modinv(p).unwrap_or_default();
    let zz = mul(&inverse, &inverse);
    (mul(&x, &zz), mul(&y, &mul(&inverse, &zz)))
}
