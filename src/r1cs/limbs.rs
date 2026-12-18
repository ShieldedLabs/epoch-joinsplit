//! Integer hints for scalar and bit-sliced witness generation.
//!
//! Field products and ordinary divisions use stack-sized limb arrays. Wider
//! operands and linear combinations use arbitrary-precision arithmetic.

use super::circuit::{Bus, Division, Numerator};
use num_bigint::BigUint;
use smallvec::SmallVec;

/// One integer per invocation, usually no wider than a field product.
pub(super) type Digits = SmallVec<[u64; 8]>;
type Quotients = SmallVec<[(Digits, Digits); 1]>;

fn big(x: &[u64]) -> BigUint {
    BigUint::new(
        x.iter()
            .flat_map(|&w| [w as u32, (w >> 32) as u32])
            .collect(),
    )
}

fn padded<const N: usize>(x: &[u64]) -> Option<[u64; N]> {
    let mut out = [0; N];
    out.get_mut(..x.len())?.copy_from_slice(x);
    Some(out)
}

impl Division {
    pub(super) fn remainder_bits(&self) -> u32 {
        match self.numerator {
            Numerator::Linear { .. } => self.modulus.bits() as u32,
            _ => self.width,
        }
    }

    /// Read each operand once for the entire batch. Scalar evaluation supplies a
    /// single invocation. In a bit-sliced batch, each operand is transposed once.
    pub(super) fn evaluate<T: AsRef<[Digits]>>(
        &self,
        lanes: usize,
        read: impl Fn(&Bus) -> T,
    ) -> Result<Quotients, String> {
        let mut results = Quotients::with_capacity(lanes);
        let modulus = &self.modulus;
        let divide = |n: BigUint| -> Result<_, String> {
            let q = &n / modulus;
            if matches!(self.numerator, Numerator::Linear { .. })
                && q.bits() > u64::from(self.width)
            {
                return Err("linear quotient out of range".into());
            }
            let r = n - &q * modulus;
            Ok((q.iter_u64_digits().collect(), r.iter_u64_digits().collect()))
        };
        let (xs, ys) = match &self.numerator {
            Numerator::Value(x) => (read(x), None),
            Numerator::Product(x, y) => (read(x), Some(read(y))),
            Numerator::Linear { terms, product } => {
                let inputs: Vec<_> = terms.iter().map(|(c, x)| (c, read(x))).collect();
                let factors = product.as_ref().map(|(x, y)| (read(x), read(y)));
                for i in 0..lanes {
                    let mut n: BigUint = inputs.iter().map(|(c, x)| *c * big(&x.as_ref()[i])).sum();
                    if let Some((a, b)) = &factors {
                        n += big(&a.as_ref()[i]) * big(&b.as_ref()[i]);
                    }
                    results.push(divide(n)?);
                }
                return Ok(results);
            }
        };
        let d = limbs::<4>(modulus);
        for (i, x) in xs.as_ref().iter().enumerate() {
            let y = ys.as_ref().map(|ys| &ys.as_ref()[i]);
            let wide = match y {
                None => padded(x),
                Some(y) => padded(x).zip(padded(y)).map(|(x, y)| mul(&x, &y)),
            };
            if let Some((n, d)) = wide.zip(d) {
                let (q, r) = div_rem(&n, &d);
                results.push((Digits::from_buf(q), Digits::from_slice(&r)));
            } else {
                let n = y.map_or_else(|| big(x), |y| big(x) * big(y));
                results.push(divide(n)?);
            }
        }
        Ok(results)
    }
}

pub(super) fn mersenne(w: &[u64], base: usize, pin: u32, bits: u32, k: u32) -> u64 {
    let mask = (1u64 << k) - 1;
    let mut sum = 0;
    for i in (0..bits).step_by(k as usize) {
        sum += super::bus::read_chunk(w, base, pin + i, k.min(bits - i));
        sum = (sum & mask) + (sum >> k);
    }
    sum & mask
}

/// An operand of up to 256 bits.
pub(super) type Narrow = [u64; 4];
/// A product, or a numerator, of up to 512 bits.
pub(super) type Wide = [u64; 8];

/// `x` as limbs, if it fits.
pub(super) fn limbs<const N: usize>(x: &BigUint) -> Option<[u64; N]> {
    let mut out = [0; N];
    let mut digits = x.iter_u64_digits();
    if digits.len() > N {
        return None;
    }
    out.iter_mut()
        .zip(&mut digits)
        .for_each(|(limb, digit)| *limb = digit);
    Some(out)
}

/// The significant limbs of `x`: without its high zero limbs.
pub(super) fn significant(x: &[u64]) -> &[u64] {
    let len = x.iter().rposition(|&limb| limb != 0).map_or(0, |i| i + 1);
    &x[..len]
}

/// `x * y`.
pub(super) fn mul(x: &Narrow, y: &Narrow) -> Wide {
    let mut out = [0u64; 8];
    for (i, &a) in x.iter().enumerate() {
        if a == 0 {
            continue;
        }
        let mut carry = 0u128;
        for (j, &b) in y.iter().enumerate() {
            let t = u128::from(a) * u128::from(b) + u128::from(out[i + j]) + carry;
            out[i + j] = t as u64;
            carry = t >> 64;
        }
        out[i + 4] = carry as u64;
    }
    out
}

/// The quotient and remainder of `x` by the nonzero `d`.
///
/// Schoolbook division by limbs (Knuth's algorithm D), with the quotient limb estimated
/// from the divisor's top limb alone: the estimate is never too small and at most two too
/// large, and it is corrected by adding the divisor back.
pub(super) fn div_rem(x: &Wide, d: &Narrow) -> (Wide, Narrow) {
    let n = significant(d).len();
    assert!(n != 0, "division by zero");
    let m = significant(x).len();
    let mut q = [0u64; 8];
    if n == 1 {
        let d0 = u128::from(d[0]);
        let mut r = 0u128;
        for i in (0..m).rev() {
            let t = (r << 64) | u128::from(x[i]);
            q[i] = (t / d0) as u64;
            r = t % d0;
        }
        return (q, [r as u64, 0, 0, 0]);
    }
    if m < n {
        return (q, [x[0], x[1], x[2], x[3]]);
    }
    // Shift both so that the divisor's top bit is set. The numerator gains a limb.
    let shift = d[n - 1].leading_zeros();
    let (mut u, mut v) = ([0u64; 9], [0u64; 4]);
    u[..8].copy_from_slice(x);
    v[..n].copy_from_slice(&d[..n]);
    if shift != 0 {
        for i in (1..n).rev() {
            v[i] = (v[i] << shift) | (v[i - 1] >> (64 - shift));
        }
        v[0] <<= shift;
        for i in (1..=m).rev() {
            u[i] = (u[i] << shift) | (u[i - 1] >> (64 - shift));
        }
        u[0] <<= shift;
    }
    let top = u128::from(v[n - 1]);
    for j in (0..=m - n).rev() {
        // `u[j..=j + n]` is below `v` shifted up one limb, so the quotient limb fits.
        let head = (u128::from(u[j + n]) << 64) | u128::from(u[j + n - 1]);
        let mut digit = (head / top).min(u128::from(u64::MAX)) as u64;
        let (mut carry, mut borrow) = (0u128, false);
        for i in 0..n {
            let t = u128::from(digit) * u128::from(v[i]) + carry;
            carry = t >> 64;
            let (diff, b1) = u[j + i].overflowing_sub(t as u64);
            let (diff, b2) = diff.overflowing_sub(u64::from(borrow));
            u[j + i] = diff;
            borrow = b1 | b2;
        }
        let (diff, b1) = u[j + n].overflowing_sub(carry as u64);
        let (diff, b2) = diff.overflowing_sub(u64::from(borrow));
        u[j + n] = diff;
        let mut negative = b1 | b2;
        while negative {
            #[cfg(test)]
            tests::CORRECTIONS.with(|count| count.set(count.get() + 1));
            digit -= 1;
            let mut carry = false;
            for i in 0..n {
                let (sum, c1) = u[j + i].overflowing_add(v[i]);
                let (sum, c2) = sum.overflowing_add(u64::from(carry));
                u[j + i] = sum;
                carry = c1 | c2;
            }
            let (sum, back) = u[j + n].overflowing_add(u64::from(carry));
            u[j + n] = sum;
            // The carry out of the top limb is the remainder coming back up through zero.
            negative = !back;
        }
        q[j] = digit;
    }
    let mut r = [0u64; 4];
    for i in 0..n {
        r[i] = if shift == 0 {
            u[i]
        } else {
            (u[i] >> shift) | (u[i + 1] << (64 - shift))
        };
    }
    (q, r)
}

fn is_zero(x: &Narrow) -> bool {
    x.iter().all(|&limb| limb == 0)
}

/// Whether `x < y`.
fn less(x: &Narrow, y: &Narrow) -> bool {
    for i in (0..4).rev() {
        if x[i] != y[i] {
            return x[i] < y[i];
        }
    }
    false
}

/// `x - y` modulo `2^256`, and whether it borrowed.
fn sub(x: &Narrow, y: &Narrow) -> (Narrow, bool) {
    let mut out = [0u64; 4];
    let mut borrow = false;
    for i in 0..4 {
        let (diff, b1) = x[i].overflowing_sub(y[i]);
        let (diff, b2) = diff.overflowing_sub(u64::from(borrow));
        out[i] = diff;
        borrow = b1 | b2;
    }
    (out, borrow)
}

/// The number of trailing zero bits of the nonzero `x`.
fn trailing_zeros(x: &Narrow) -> u32 {
    let limb = x.iter().position(|&limb| limb != 0).expect("nonzero");
    64 * limb as u32 + x[limb].trailing_zeros()
}

/// `x - y` modulo `m`, for `x` and `y` below `m`.
fn sub_mod(x: &Narrow, y: &Narrow, m: &Narrow) -> Narrow {
    let (mut out, borrow) = sub(x, y);
    if borrow {
        let mut carry = false;
        for i in 0..4 {
            let (sum, c1) = out[i].overflowing_add(m[i]);
            let (sum, c2) = sum.overflowing_add(u64::from(carry));
            out[i] = sum;
            carry = c1 | c2;
        }
    }
    out
}

/// `x >> k`, for `k` in `1..=63`.
fn shr(x: &Narrow, k: u32) -> Narrow {
    [
        (x[0] >> k) | (x[1] << (64 - k)),
        (x[1] >> k) | (x[2] << (64 - k)),
        (x[2] >> k) | (x[3] << (64 - k)),
        x[3] >> k,
    ]
}

/// `x / 2^k` modulo the odd `m`, for `x` below `m` and `k` in `1..=63`. `inverse` is
/// `-1 / m` modulo `2^64`: adding that multiple of `m` clears the low `k` bits.
fn halve(x: &Narrow, k: u32, m: &Narrow, inverse: u64) -> Narrow {
    let factor = x[0].wrapping_mul(inverse) & ((1 << k) - 1);
    let mut sum = [0u64; 5];
    let mut carry = 0u128;
    for i in 0..4 {
        let t = u128::from(factor) * u128::from(m[i]) + u128::from(x[i]) + carry;
        sum[i] = t as u64;
        carry = t >> 64;
    }
    sum[4] = carry as u64;
    let mut out = [0u64; 4];
    for i in 0..4 {
        out[i] = (sum[i] >> k) | (sum[i + 1] << (64 - k));
    }
    out
}

/// `x / y` modulo the odd `m` (at least 3), or zero when `y` has no inverse modulo `m`.
///
/// The binary extended Euclidean algorithm, with the numerator in place of the usual one:
/// it keeps `u * y = a * x` and `v * y = b * x` modulo `m` while it reduces `a` and `b` to
/// their greatest common divisor. Where that is one, its cofactor is the quotient.
pub(super) fn quotient(x: &Narrow, y: &Narrow, m: &Narrow) -> Narrow {
    assert!(m[0] & 1 == 1 && (m[0] > 1 || m[1..] != [0; 3]));
    let reduce = |value: &Narrow| {
        let mut wide = [0u64; 8];
        wide[..4].copy_from_slice(value);
        div_rem(&wide, m).1
    };
    // Newton's iteration doubles the correct low bits of the inverse of `m`, from three.
    let mut inverse = m[0];
    for _ in 0..5 {
        inverse = inverse.wrapping_mul(2u64.wrapping_sub(m[0].wrapping_mul(inverse)));
    }
    let inverse = inverse.wrapping_neg();
    // Halves `a` until it is odd, and its cofactor `u` with it.
    let odd = |a: &mut Narrow, u: &mut Narrow| {
        let mut k = trailing_zeros(a);
        while k != 0 {
            let step = k.min(63);
            *a = shr(a, step);
            *u = halve(u, step, m, inverse);
            k -= step;
        }
    };
    let (mut a, mut u) = (reduce(y), reduce(x));
    let (mut b, mut v) = (*m, [0u64; 4]);
    if is_zero(&a) {
        return [0; 4];
    }
    odd(&mut a, &mut u);
    // Both remainders are odd here, so their difference is even.
    while a != b {
        if less(&a, &b) {
            b = sub(&b, &a).0;
            v = sub_mod(&v, &u, m);
            odd(&mut b, &mut v);
        } else {
            a = sub(&a, &b).0;
            u = sub_mod(&u, &v, m);
            odd(&mut a, &mut u);
        }
    }
    if a == [1, 0, 0, 0] { u } else { [0; 4] }
}

#[cfg(test)]
mod tests {
    use super::*;

    thread_local! {
        /// How often [`div_rem`] has added the divisor back on this thread.
        pub(super) static CORRECTIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    }

    fn big(x: &[u64]) -> BigUint {
        x.iter()
            .rev()
            .fold(BigUint::default(), |acc, &limb| (acc << 64) + limb)
    }

    /// A deterministic stream of limbs that are random, or one of the values at which carries,
    /// borrows and quotient estimates change.
    struct Limbs(u64);
    impl Limbs {
        fn next(&mut self) -> u64 {
            self.0 = self
                .0
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let x = self.0 ^ (self.0 >> 29);
            let random = x.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ (x >> 32);
            match (x >> 60) & 7 {
                0 => 0,
                1 => u64::MAX,
                2 => 1 << 63,
                3 => (1 << 63) - 1,
                4 => 1,
                _ => random,
            }
        }
        /// An integer of at most `limbs` limbs in an array of `N`.
        fn integer<const N: usize>(&mut self, limbs: usize) -> [u64; N] {
            let mut out = [0; N];
            out.iter_mut()
                .take(limbs)
                .for_each(|limb| *limb = self.next());
            out
        }
    }

    #[test]
    fn products_match_arbitrary_precision() {
        let mut limbs = Limbs(1);
        for _ in 0..20_000 {
            let (x, y): (Narrow, Narrow) = (limbs.integer(4), limbs.integer(4));
            assert_eq!(big(&mul(&x, &y)), big(&x) * big(&y));
        }
    }

    #[test]
    fn quotients_and_remainders_match_arbitrary_precision() {
        let mut limbs = Limbs(2);
        CORRECTIONS.with(|count| count.set(0));
        for round in 0..400_000 {
            let x: Wide = limbs.integer(1 + round % 8);
            let d: Narrow = limbs.integer(1 + (round / 8) % 4);
            if is_zero(&d) {
                continue;
            }
            let (q, r) = div_rem(&x, &d);
            let (x, d) = (big(&x), big(&d));
            assert_eq!(big(&q), &x / &d, "{x} / {d}");
            assert_eq!(big(&r), &x % &d, "{x} % {d}");
        }
        // The estimate of a quotient limb must have been too large often enough to try the
        // correction, once and twice over.
        let corrected = CORRECTIONS.with(|count| count.get());
        assert!(corrected > 1000, "only {corrected} corrected estimates");
    }

    #[test]
    fn field_quotients_match_modular_inversion() {
        let pallas: Narrow = [
            0x992d_30ed_0000_0001,
            0x2246_98fc_094c_f91b,
            0,
            0x4000_0000_0000_0000,
        ];
        let mut limbs = Limbs(3);
        let check = |x: &Narrow, y: &Narrow, m: &Narrow| {
            let (bx, by, bm) = (big(x), big(y), big(m));
            let expected = by
                .modinv(&bm)
                .map(|inverse| bx * inverse % &bm)
                .unwrap_or_default();
            assert_eq!(
                big(&quotient(x, y, m)),
                expected,
                "{x:x?} / {y:x?} mod {m:x?}"
            );
        };
        let (zero, one) = ([0u64; 4], [1u64, 0, 0, 0]);
        let less_one = sub(&pallas, &one).0;
        let twice = [
            pallas[0] << 1,
            (pallas[1] << 1) | (pallas[0] >> 63),
            0,
            1 << 63,
        ];
        for x in [zero, one, less_one, pallas, twice, [u64::MAX; 4]] {
            for y in [
                zero,
                one,
                less_one,
                pallas,
                twice,
                [u64::MAX; 4],
                [0, 0, 0, 1],
                [2, 0, 0, 0],
            ] {
                check(&x, &y, &pallas);
            }
        }
        for round in 0..20_000 {
            let (x, y): (Narrow, Narrow) = (limbs.integer(4), limbs.integer(4));
            check(&x, &y, &pallas);
            // A denominator with many trailing zeros takes more than one step to make odd.
            let mut shifted = [0u64; 4];
            let by = round % 250;
            for i in by / 64..4 {
                let low = if i > by / 64 && by % 64 != 0 {
                    y[i - by / 64 - 1] >> (64 - by % 64)
                } else {
                    0
                };
                shifted[i] = (y[i - by / 64] << (by % 64)) | low;
            }
            check(&x, &shifted, &pallas);
            // Any odd modulus, prime or not, of any length.
            let mut m: Narrow = limbs.integer(1 + round % 4);
            m[0] |= 1;
            if m == one {
                m[0] = 3;
            }
            check(&x, &y, &m);
            // A denominator that shares a factor with the modulus has no inverse.
            let shared: Narrow = [3 * ((limbs.next() >> 2) | 1), 0, 0, 0];
            let m: Narrow = [3 * ((limbs.next() >> 2) | 1), 0, 0, 0];
            check(&x, &shared, &m);
            check(&x, &y, &[15, 0, 0, 0]);
        }
    }
}
