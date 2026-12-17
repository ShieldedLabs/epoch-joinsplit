//! Honest sender only. At a fixed stage exit and fixed opened leaves,
//! the low free coefficients must cover all inherited readings.
//! See Privacy/Query.lean for the fold-by-fold argument.
use super::encoder::{Encoder, domain::Domain};
use crate::{eq, field::gf64_mul as mul};
use std::array;

pub(super) fn check(codes: &[Encoder; 3], samples: &[Vec<usize>; 3]) -> Result<(), String> {
    for (code, xs) in codes.iter().zip(samples) {
        if xs.len() != code.shape.queries
            || xs.windows(2).any(|p| p[0] >= p[1])
            || xs.last().is_none_or(|&x| x >= code.shape.n())
        {
            return Err("invalid privacy sample".into());
        }
    }
    let [a, b, c] = samples;
    if !link::<12>(&codes[0].domain, 16, a, b) || !link::<3>(&codes[1].domain, 32, b, c) {
        return Err("dependent outer query positions".into());
    }
    Ok(())
}

// Two readings whose positions differ in this bit give one reading on
// each endpoint. Pass one to the next fold and keep one on the odd half.
// A lone reading needs just the odd half once the folded word is fixed.
fn link<const H: usize>(d: &Domain, w: usize, xs: &[usize], ys: &[usize]) -> bool {
    let mut live = xs.to_vec();
    for i in 0..w.ilog2() as usize {
        let bit = 1 << i;
        let mut carry = Vec::new();
        let mut reps = Vec::new();
        for x in live {
            let a = x & !bit;
            if reps.last() == Some(&a) {
                carry.push(a);
            } else {
                reps.push(a);
            }
        }
        let coords: Vec<_> = reps.iter().map(|&x| d.coords(x, i + 1, i + 2)[0]).collect();
        let lanes = w >> (i + 1);
        let ok = if i == 0 {
            independent(&coords, weights::<H>(d, w, &reps, ys), lanes - 3)
        } else {
            independent(&coords, weights::<1>(d, w, &reps, ys), lanes)
        };
        if !ok {
            return false;
        }
        if carry.is_empty() {
            return true;
        }
        live = carry;
    }
    false
}

// Multiply by Y + root in the normalized subspace basis.
// If bit b is occupied, use s_b² = s_b + beta_b s_(b+1) and carry.
fn extend(a: &[u64; 64], n: usize, root: u64, d: &Domain) -> [u64; 64] {
    let mut out = [0; 64];
    for (j, &c) in a[..n].iter().enumerate() {
        out[j] ^= mul(root, c);
        let mut v = c;
        for b in 0..j.trailing_ones() as usize {
            out[j + 1 - (1 << b)] ^= v;
            let r = d.tw[b][1];
            v = mul(v, mul(r, r) ^ r);
        }
        out[j + 1] ^= v;
    }
    out
}

// G vanishes on the new positions. Return F_x(G Y^k) for each old x.
fn weights<const H: usize>(d: &Domain, w: usize, old: &[usize], new: &[usize]) -> Vec<[u64; H]> {
    let mut g = [0; 64];
    g[0] = 1;
    for (j, &x) in new.iter().enumerate() {
        g = extend(&g, j + 1, x as u64, d);
    }
    let t = new.len();
    let polynomials: [_; H] = array::from_fn(|k| {
        if k > 0 {
            g = extend(&g, t + k, 0, d);
        }
        g
    });
    let start = w.ilog2() as usize;
    let bits = (t + H).next_power_of_two().ilog2() as usize;
    old.iter()
        .map(|&x| {
            let basis = eq::monomial_weights_gf64(&d.coords(x, start, start + bits));
            array::from_fn(|k| (0..=t + k).fold(0, |s, j| s ^ mul(basis[j], polynomials[k][j])))
        })
        .collect()
}

// Eliminate one evaluation at a time in a vector of H polynomials.
// The pivot with greatest capacity can absorb every other component.
fn independent<const H: usize>(x: &[u64], mut v: Vec<[u64; H]>, width: usize) -> bool {
    let mut room = [width; H];
    for i in 0..x.len() {
        let a = v[i];
        let Some(p) = (0..H)
            .filter(|&k| room[k] > 0 && a[k] != 0)
            .max_by_key(|&k| room[k])
        else {
            return false;
        };
        room[p] -= 1;
        for j in i + 1..x.len() {
            let b = v[j][p];
            for k in 0..H {
                if k != p {
                    v[j][k] = mul(a[p], v[j][k]) ^ mul(a[k], b);
                }
            }
            v[j][p] = mul(x[j] ^ x[i], b);
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        F128,
        field::gf64_inv,
        outer::{STAGES, terminal::echelon},
    };

    fn basis(p: &[u64], n: usize) -> Vec<u64> {
        let mut v = vec![1; n];
        for j in 1..n {
            v[j] = mul(v[j & (j - 1)], p[j.trailing_zeros() as usize]);
        }
        v
    }

    // Interpolate G(Y)Y^k from its values at t+H points. This checks the
    // actual coefficients without using the sender's carry recurrence.
    fn dense<const H: usize>(
        old: &Domain,
        new: &Domain,
        w: usize,
        xs: &[usize],
        ys: &[usize],
    ) -> bool {
        let n = ys.len() + H;
        let mut system = (0..n)
            .map(|y| {
                let mut row = basis(&new.coords(y, 0, new.tw.len()), n);
                let mut v = ys.iter().fold(1, |v, &root| mul(v, (y ^ root) as u64));
                for _ in 0..H {
                    row.push(v);
                    v = mul(v, y as u64);
                }
                row
            })
            .collect::<Vec<_>>();
        for j in 0..n {
            let k = (j..n).find(|&k| system[k][j] != 0).unwrap();
            system.swap(j, k);
            let (left, rest) = system.split_at_mut(j);
            let (pivot, right) = rest.split_first_mut().unwrap();
            let inv = gf64_inv(pivot[j]).unwrap();
            for v in &mut pivot[j..] {
                *v = mul(*v, inv);
            }
            for row in left.iter_mut().chain(right) {
                let c = row[j];
                for (x, &y) in row[j..].iter_mut().zip(&pivot[j..]) {
                    *x ^= mul(c, y);
                }
            }
        }
        let start = w.ilog2() as usize;
        let mut equations = vec![];
        for (&x, fast) in xs.iter().zip(weights::<H>(old, w, xs, ys)) {
            let b = basis(&old.coords(x, start, old.tw.len()), n);
            let lanes = basis(&old.coords(x, 1, start), w / 2);
            let mut row = vec![];
            for (k, actual) in fast.into_iter().enumerate() {
                let v = (0..n).fold(0, |s, j| s ^ mul(system[j][n + k], b[j]));
                assert_eq!(actual, v);
                for &scale in &lanes[..w / 2 - 3] {
                    row.push(F128::from_gf64(mul(v, scale)));
                }
            }
            equations.push(row);
        }
        echelon(&mut equations, (w / 2 - 3) * H)
    }

    #[test]
    fn pairs_pass_down_to_the_next_fold() {
        let codes: [_; 3] = std::array::from_fn(|i| Encoder::new(i as u16, STAGES[i]));
        let [d, e, _] = codes.each_ref().map(|c| &c.domain);
        let ys = (1..=38).map(|i| 127 * i).collect::<Vec<_>>();
        // The first odd half sees identical functionals. Their other
        // independent constraint is on the folded word.
        assert!(!dense::<12>(d, e, 16, &[32, 33], &ys));
        assert!(link::<12>(d, 16, &[32, 33], &ys));
        assert!(link::<12>(d, 16, &[32, 33, 34, 35], &ys));
    }

    #[test]
    fn matches_dense_elimination_and_rejects_repeated_readings() {
        let codes = std::array::from_fn(|i| Encoder::new(i as u16, STAGES[i]));
        let [d, e, f] = codes.each_ref().map(|c| &c.domain);
        let mut seed = 719u64;
        for trial in 0..100 {
            let mut pos = STAGES.map(|s| {
                let mut v = Vec::new();
                while v.len() < s.queries {
                    seed ^= seed << 13;
                    seed ^= seed >> 7;
                    seed ^= seed << 17;
                    let x = (seed >> 32) as usize % s.n();
                    if !v.contains(&x) {
                        v.push(x);
                    }
                }
                v.sort_unstable();
                v
            });
            let [a, b, c] = &mut pos;
            if a.windows(2).all(|x| x[0] / 2 != x[1] / 2) {
                assert_eq!(link::<12>(d, 16, a, b), dense::<12>(d, e, 16, a, b));
            }
            if b.windows(2).all(|x| x[0] / 2 != x[1] / 2) {
                assert_eq!(link::<3>(e, 32, b, c), dense::<3>(e, f, 32, b, c));
            }
            if trial == 0 {
                check(&codes, &pos).unwrap();
            }
            // A reading from block zero is fixed if the successor opens zero.
            let link = trial % 2;
            pos[link][0] = 0;
            pos[link + 1][0] = 0;
            if link == 0 {
                assert!(!dense::<12>(d, e, 16, &pos[0], &pos[1]));
            } else {
                assert!(!dense::<3>(e, f, 32, &pos[1], &pos[2]));
            }
            assert_eq!(
                check(&codes, &pos).unwrap_err(),
                "dependent outer query positions"
            );
        }
        // Clustered positions force a dependence without an overlapping zero.
        let mut pos = STAGES.map(|s| (1..=s.queries).map(|i| 123 * i).collect::<Vec<_>>());
        for i in 0..16 {
            pos[0][i] = 160 + i;
        }
        assert!(!dense::<12>(d, e, 16, &pos[0], &pos[1]));
        assert_eq!(
            check(&codes, &pos).unwrap_err(),
            "dependent outer query positions"
        );
        pos[0][1] = pos[0][0];
        assert_eq!(check(&codes, &pos).unwrap_err(), "invalid privacy sample");
    }
}
