//! Loaded only in a scratch copy as outer::rank::image.
#[path = "guard.rs"]
pub mod guard;
#[path = "shear.rs"]
pub mod shear;
use super::*;
use crate::{eq::eq_table_boolean, sumcheck::fold_layer_in_place};

fn plain_transpose(code: &Encoder, positions: &[usize], weights: &[F128], folds: &[F128]) -> Row {
    let mut out = vec![F128::ZERO; code.shape.k >> folds.len()];
    crate::outer::encoder::accumulate_transpose(&mut out, &code.domain, positions, weights, folds);
    out
}

const Z: F128 = F128::ZERO;
type Matrix = Vec<Row>;

fn axpy(y: &mut [F128], c: F128, x: &[F128]) {
    if c == Z {
        return;
    }
    let c = PrecompR::new(c);
    for (v, &u) in y.iter_mut().zip(x) {
        *v = v.xor(c.mul(u));
    }
}

// Pivot only on the specified variables, retaining all residual equations.
fn eliminate(a: &mut Matrix, n: usize) -> Vec<usize> {
    let mut pivots = vec![];
    for j in 0..n {
        let r = pivots.len();
        let Some(k) = (r..a.len()).find(|&k| a[k][j] != Z) else {
            continue;
        };
        a.swap(r, k);
        let (head, tail) = a.split_at_mut(r + 1);
        let p = &mut head[r][j..];
        let inv = PrecompR::new(p[0].inv().unwrap());
        for x in p.iter_mut() {
            *x = inv.mul(*x);
        }
        for row in tail {
            let c = row[j];
            axpy(&mut row[j..], c, p);
        }
        pivots.push(j);
        if pivots.len() == a.len() {
            break;
        }
    }
    pivots
}

struct Lift {
    columns: Vec<(usize, usize)>,
    rows: Matrix,
    pivots: Vec<usize>,
    lanes: Vec<Vec<usize>>,
    h: Vec<Vec<u64>>,
    lambda: Row,
}

impl Lift {
    // Solve the homogeneous observations backwards, allowing every nonpivot mask.
    fn kernel(&self, exit: &Row, next: &mut impl FnMut() -> F128) -> Row {
        let mut x = vec![Z; self.columns.len()];
        for (j, v) in x.iter_mut().enumerate() {
            if !self.pivots.contains(&j) {
                *v = next();
            }
        }
        x.extend_from_slice(exit);
        for (row, &p) in self.rows.iter().zip(&self.pivots).rev() {
            x[p] = dot(row, &x);
        }
        let mut word = vec![Z; self.lanes.iter().map(Vec::len).sum()];
        let zero = &self.lanes[0];
        for (&k, &v) in zero.iter().zip(exit) {
            word[k] = v;
        }
        for (&(a, j), &v) in self.columns.iter().zip(&x) {
            let lane = &self.lanes[a];
            word[lane[j]] = v;
            for (p, &k) in self.h.iter().zip(lane) {
                word[k] = word[k].xor(v.mul_gf64(p[j]));
            }
        }
        for (a, lane) in self.lanes.iter().enumerate().skip(1) {
            for (&k, &i) in zero.iter().zip(lane) {
                word[k] = word[k].xor(self.lambda[a].mul(word[i]));
            }
        }
        let inv = self.lambda[0].inv().unwrap();
        for &k in zero {
            word[k] = word[k].mul(inv);
        }
        word
    }
}

// Eliminate all nonzero lanes at fixed exit. A dependent combination can still
// see the next word, so carry its exact form into the next block.
fn reduce(b: &Block, code: &Encoder, carry: Matrix, full: bool) -> (Matrix, Option<Lift>) {
    let w = code.shape.width();
    let t = b.positions.len();
    let lambda = eq_table_boolean(&b.folds);
    let inv = lambda[0].inv().unwrap();
    let mut lanes = vec![vec![]; w];
    for (i, &k) in b.indices.iter().enumerate() {
        if k % w != 0 {
            assert_eq!(lanes[k % w].len(), k / w);
        }
        lanes[k % w].push(i)
    }
    let n = lanes[1..].iter().map(Vec::len).max().unwrap();
    let zero = &lanes[0];
    assert_eq!(b.indices[zero[n - 1]], (n - 1) * w);
    let h = interpolation(
        b.positions
            .iter()
            .map(|&x| basis(&code.domain.coords(x, 0, code.domain.tw.len()), n))
            .collect(),
    )
    .unwrap();
    let mut forms: Vec<_> = b.forms.iter().chain(&carry).collect();

    // For a full word first try 16 extra coefficients per lane. Apply any
    // residual combinations to the original forms and check all other columns.
    let mut rest = vec![];
    let split = if full { (t + 16).min(n) } else { n };
    for (lo, hi) in [(t, split), (split, n)] {
        if lo == hi || forms.is_empty() {
            break;
        }
        let cols: Vec<_> = (1..w)
            .flat_map(|a| (lo..hi.min(lanes[a].len())).map(move |j| (a, j)))
            .collect();
        let mut rows = forms
            .iter()
            .enumerate()
            .map(|(i, f)| {
                assert_eq!(f.len(), b.indices.len());
                let mut r = vec![];
                for a in 1..w {
                    let l = &lanes[a];
                    let c = lambda[a].mul(inv);
                    let u = |j: usize| f[l[j]].xor(f[zero[j]].mul(c));
                    let base: Row = (0..t).map(u).collect();
                    for j in lo..hi.min(l.len()) {
                        r.push(
                            h.iter()
                                .zip(&base)
                                .fold(u(j), |v, (p, &x)| v.xor(x.mul_gf64(p[j]))),
                        );
                    }
                }
                if hi < n {
                    r.resize(cols.len() + forms.len(), Z);
                    r[cols.len() + i] = F128::ONE;
                } else {
                    r.extend(zero.iter().map(|&k| f[k].mul(inv)));
                }
                r
            })
            .collect();
        let pivots = eliminate(&mut rows, cols.len());
        let tail = rows.split_off(pivots.len());
        if hi == n {
            let out = tail.into_iter().map(|r| r[cols.len()..].to_vec()).collect();
            return (
                out,
                (!full).then_some(Lift {
                    columns: cols,
                    rows,
                    pivots,
                    lanes,
                    h,
                    lambda,
                }),
            );
        }
        rest = tail
            .into_iter()
            .map(|r| {
                let mut f = vec![Z; b.indices.len()];
                for (&c, &a) in r[cols.len()..].iter().zip(&forms) {
                    axpy(&mut f, c, a);
                }
                f
            })
            .collect::<Matrix>();
        forms = rest.iter().collect();
    }
    assert!(full && forms.is_empty());
    (vec![], None)
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut x = self.0;
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
        x ^ (x >> 31)
    }
    fn field(&mut self) -> F128 {
        F128::new(self.next(), self.next())
    }
    fn point(&mut self, n: usize) -> Row {
        (0..n).map(|_| self.field()).collect()
    }
}

// Two experiments. Keep the homogeneous mask-weight part, or include
// a dense synthetic public claim and the actual link and OOD updates.
fn observe(key: &Key, pos: &[Vec<usize>; 3], seed: u64, mixed: bool, full: bool) -> (Audit, Row) {
    observations(key, pos, seed, mixed, full, None)
}

fn observations(
    key: &Key,
    pos: &[Vec<usize>; 3],
    seed: u64,
    mixed: bool,
    full: bool,
    shear: Option<F128>,
) -> (Audit, Row) {
    let mut rng = Rng(seed);
    let mut a = Audit::new(key.masks);
    let mut q = if mixed {
        rng.point(key.masks.word_len())
    } else {
        vec![Z; key.masks.word_len()]
    };
    let weights = rng.point(key.masks.total_masks);
    for (&i, &x) in a.stages[0].indices.iter().zip(&weights) {
        q[i] = x;
    }
    let last_pair = [q[q.len() - 2], q[q.len() - 1]];
    for (s, code) in key.encoders.iter().enumerate() {
        let shape = code.shape;
        let mut anchors: Vec<_> = (0..shape.anchors)
            .map(|_| Evaluation {
                point: rng.point(shape.dim()),
                value: Z,
            })
            .collect();
        for &f in shape.fresh {
            let fresh: Matrix = (0..f)
                .map(|_| rng.point(q.len().ilog2() as usize - 1))
                .collect();
            let r = rng.field();
            a.record(&q, &anchors, &fresh, r).unwrap();
            for p in &mut anchors {
                p.point.remove(0);
            }
            fold_layer_in_place(&mut q, r, false);
            if mixed {
                for p in &a.pending {
                    axpy(&mut q, rng.field(), &eq_table_boolean(p));
                }
            }
        }
        if s == 0 && full {
            // The first mask block has full row rank at fixed exit (asserted below).
            // Any second-stage input is reachable via the first lane. A direction
            // on the last pair cancels the fold and can enforce the public claim.
            if mixed {
                let n = key.masks.word_len();
                let r = a.stages[0].folds[0];
                assert_ne!(last_pair[0].mul(r), last_pair[1].mul(F128::ONE.xor(r)));
                assert!(a.stages[0].indices.last().copied().unwrap() < n - 2);
            }
            a.stages[0].indices = (0..shape.k).map(|i| i * shape.width()).collect();
            a.stages[0].forms.clear();
        }
        a.open(code, &pos[s]).unwrap();
        if s < 2 {
            if let Some(z) = shear {
                shear::adjust(&mut a.stages[s + 1], s, z);
            }
            if mixed {
                let weights = rng.point(shape.queries);
                let link = match shear {
                    Some(z) => shear::transpose(code, z, &pos[s], &weights),
                    None => plain_transpose(code, &pos[s], &weights, &[]),
                };
                axpy(&mut q, F128::ONE, &link);
            }
        }
    }
    assert!(independent(
        a.pending
            .iter()
            .map(|p| eq_table_boolean(p)[..32].to_vec())
            .collect()
    ));
    (a, weights)
}

fn ranks(key: &Key, pos: &[Vec<usize>; 3], seed: u64, mixed: bool) -> (usize, usize, bool) {
    let (a, weights) = observe(key, pos, seed, mixed, false);
    let mut lifts = vec![];
    let mut carry = vec![];
    for (s, b) in a.stages.iter().enumerate() {
        let (next, lift) = reduce(b, &key.encoders[s], carry, false);
        if s == 0 {
            assert!(next.is_empty());
        }
        carry = next;
        lifts.push(lift.unwrap());
    }
    let mask = 2247 - carry.len();
    assert_eq!(
        lifts
            .iter()
            .map(|l| l.columns.len() - l.pivots.len())
            .sum::<usize>(),
        2248 - mask
    );
    let mut failed = vec![];
    let mut kernel = vec![Z; TERMINAL];
    let mut rng = Rng(seed ^ 0xabcdef);
    for (s, b) in a.stages.iter().enumerate().rev() {
        kernel = lifts[s].kernel(&kernel, &mut || rng.field());
        assert!(b.forms.iter().all(|r| dot(r, &kernel) == Z));
        let mut word = vec![Z; STAGES[s].k * STAGES[s].width()];
        for (&i, &x) in b.indices.iter().zip(&kernel) {
            word[i] = x;
        }
        if !key.encoders[s].check_leaves(&word, &pos[s]) {
            failed.push(s);
        }
    }
    assert_eq!(dot(&kernel, &weights), Z);
    for &s in &failed {
        // A single failed random direction is inconclusive. Demonstrate
        // a stationary hidden position across the entire kernel basis.
        let code = &key.encoders[s];
        let w = code.shape.width();
        let mut frozen: Vec<_> = (0..64).filter(|x| !pos[s].contains(x)).collect();
        let mut all_zero = true;
        for free in 0..2248 - mask {
            let mut i = 0;
            let mut v = vec![Z; TERMINAL];
            for lift in lifts[s..].iter().rev() {
                v = lift.kernel(&v, &mut || {
                    i += 1;
                    if i - 1 == free { F128::ONE } else { Z }
                });
            }
            if v.iter().all(|&x| x == Z) {
                continue;
            }
            all_zero = false;
            frozen.retain(|&x| {
                let p = code.domain.coords(x, 0, code.domain.tw.len());
                let basis = basis(&p, code.shape.k);
                let mut leaf = vec![Z; w];
                for (&j, &c) in a.stages[s].indices.iter().zip(&v) {
                    leaf[j % w] = leaf[j % w].xor(c.mul_gf64(basis[j / w]));
                }
                leaf.iter().all(|&x| x == Z)
            });
        }
        assert!(
            !frozen.is_empty(),
            "could not certify stationary leaf at stage {}",
            s + 1
        );
        print!(
            " stage {} frozen {} ",
            s + 1,
            if all_zero {
                "entire word".to_string()
            } else {
                format!("{frozen:?}")
            }
        );
    }
    let moving = failed.is_empty();
    if mask == 2247 {
        return (mask, mask, moving);
    }
    let (all, _) = observe(key, pos, seed, mixed, true);
    let mut carry = vec![];
    for s in 1..3 {
        carry = reduce(&all.stages[s], &key.encoders[s], carry, true).0;
    }
    let full = 2247 - carry.len();
    assert!(mask <= full);
    (mask, full, moving)
}

pub fn run() {
    let masks = MaskSchedule::build();
    let key = Key::new(&[], &masks).unwrap();
    for s in 0..2 {
        let w = STAGES[s + 1].width();
        for case in 0..11 {
            let expected = match (s, case) {
                (_, 1..=3) => (2246, 2246, true),
                (0, 4 | 5 | 9) => (2247, 2247, false),
                (1, 4) => (2239, 2246, false),
                (1, 5) => (2239, 2246, true),
                (_, 7) => (2246, 2247, true),
                (0, 8) => (2233, 2247, true),
                (1, 8) => (2241, 2247, true),
                (_, 10) => (2245, 2245, true),
                _ => (2247, 2247, true),
            };
            for trial in 0..2 {
                let mut pos: [Vec<usize>; 3] = Default::default();
                let mut rng = Rng(999 + s as u64 + trial * 317);
                match case {
                    0 => {}
                    10 => {
                        pos[s].extend([3, w + 3]);
                        pos[s + 1].extend([0, 1]);
                    }
                    1 => {
                        pos[s].push(3);
                        pos[s + 1].push(0)
                    }
                    2 => {
                        pos[s].push(w + 3);
                        pos[s + 1].push(1)
                    }
                    3 => {
                        pos[s].push(2 * w + 3);
                        pos[s + 1].extend([2, 3])
                    }
                    4 => {
                        pos[s].extend((2 * w..4 * w).step_by(2));
                        pos[s + 1].push(2)
                    }
                    5 => pos[s].extend(137 * w..138 * w),
                    8 => {
                        for j in 0..STAGES[s].queries {
                            pos[s].push(w * (j / 5 + if s == 0 { 8 } else { 2 }) + j % 5);
                        }
                        if s == 0 {
                            pos[1].extend([8, 10, 12, 14])
                        } else {
                            pos[2].extend([2, 4])
                        }
                    }
                    9 => {
                        for j in 0..STAGES[s].queries {
                            pos[s].push(w * (j / 5) + 2 * (j % 5));
                        }
                        pos[s + 1].extend((1..=5).map(|i| 2 * i));
                    }
                    _ => {
                        for i in 0..(case + 2 + s) {
                            let x = w * (1000 + 73 * i) + 2 * ((trial as usize + 3 * i) % (w / 2));
                            pos[s].extend([x, x + 1]);
                        }
                    }
                }
                for (v, shape) in pos.iter_mut().zip(STAGES) {
                    while v.len() < shape.queries {
                        let x = rng.next() as usize % shape.n();
                        if !v.contains(&x) {
                            v.push(x);
                        }
                    }
                    v.sort();
                }
                if pos.iter().enumerate().all(|(j, v)| guard::accept(j, v)) {
                    assert_eq!(expected.0, expected.1);
                    assert!(expected.2);
                }
                for mixed in [false, true] {
                    let got = ranks(&key, &pos, 8739 + trial, mixed);
                    assert_eq!(
                        got,
                        expected,
                        "link {} case {case} trial {trial} mixed {mixed}",
                        s + 1
                    );
                }
            }
            println!("link {} case {case}: {expected:?}", s + 1);
        }
    }
}
