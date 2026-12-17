//! Exhaust the possible single inherited evaluation functionals on each link.
//! This computation runs offline. Products of two degree-ten polynomials
//! fit in the first 21 degrees of each selected lane.
use epoch_joinsplit::{eq, field, outer::STAGES};
use field::{gf64_inv as inv, gf64_mul as mul};
#[allow(dead_code)]
#[path = "../../src/outer/encoder/domain.rs"]
mod domain;
use domain::Domain;

fn eval(d: &Domain, i: usize, skip: usize, bits: usize) -> Vec<u64> {
    eq::monomial_weights_gf64(&d.coords(i, skip, skip + bits))
}

// Eliminate below each pivot by cross multiplication.
fn rank(mut a: Vec<Vec<u64>>) -> usize {
    let mut r = 0;
    for j in 0..a[0].len() {
        let Some(k) = (r..a.len()).find(|&k| a[k][j] != 0) else {
            continue;
        };
        a.swap(r, k);
        let (left, right) = a.split_at_mut(r + 1);
        let p = &left[r];
        for row in right {
            let c = row[j];
            if c != 0 {
                for k in j + 1..row.len() {
                    row[k] = mul(p[j], row[k]) ^ mul(c, p[k]);
                }
            }
        }
        r += 1;
    }
    r
}

fn main() {
    for s in 0..2 {
        let a = STAGES[s];
        let b = STAGES[s + 1];
        let w = b.width();
        let old = Domain::new(a.n(), a.k);
        let new = Domain::new(b.n(), b.k);
        // The normalized RS basis is degree graded but its evaluation
        // matrix on 0..32 need not be triangular. Solve V C = monomials.
        let mut v: Vec<_> = (0..32).map(|x| eval(&new, x, 0, 5)).collect();
        let mut powers = vec![vec![0; 21]; 32];
        for (i, row) in powers.iter_mut().enumerate() {
            let mut x = 1;
            for y in row {
                *y = x;
                x = mul(x, i as u64);
            }
        }
        for j in 0..32 {
            let scale = inv(v[j][j]).unwrap();
            for x in v[j].iter_mut().chain(&mut powers[j]) {
                *x = mul(*x, scale);
            }
            for i in 0..32 {
                if i != j {
                    let c = v[i][j];
                    for k in 0..32 {
                        v[i][k] ^= mul(c, v[j][k]);
                    }
                    for k in 0..21 {
                        powers[i][k] ^= mul(c, powers[j][k]);
                    }
                }
            }
        }
        for (i, row) in v.iter().enumerate() {
            for (j, &c) in row.iter().enumerate() {
                assert_eq!(c, u64::from(i == j));
            }
        }
        // Independent check of the conversion at 32 points.
        for x in 32..64 {
            let ab = eval(&new, x, 0, 5);
            let mut expected = 1;
            for k in 0..21 {
                assert_eq!(
                    ab.iter()
                        .enumerate()
                        .fold(0, |sum, (j, &a)| sum ^ mul(a, powers[j][k])),
                    expected
                );
                expected = mul(expected, x as u64);
            }
        }
        let mut counts = [0; 12];
        for i in 0..a.n() / w {
            let f = eval(&old, i * w, w.ilog2() as usize, 5);
            let mut moments = [0; 21];
            for j in 0..32 {
                for k in 0..21 {
                    moments[k] ^= mul(f[j], powers[j][k]);
                }
            }
            let r = rank((0..11).map(|k| moments[k..k + 11].to_vec()).collect());
            let band = if i == 0 { 1 } else { 1 << i.ilog2() };
            assert_eq!(r, band.min(11), "link {} quotient {i}", s + 1);
            if i < 16 {
                // The small quotients give evaluations in the matching new band.
                // Its size equals the rank lower bound, so no point can be omitted.
                let lo = if i == 0 { 0 } else { band };
                let mut span: Vec<_> = (lo..lo + band).map(|x| eval(&new, x, 0, 6)).collect();
                span.push(eval(&old, i * w, w.ilog2() as usize, 6));
                assert_eq!(rank(span), band);
            }
            counts[r] += 1;
        }
        println!("link {} histogram {:?}", s + 1, counts);
    }
}
