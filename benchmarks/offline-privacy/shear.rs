//! Experimental outer encoder and independent checks of the offline argument.
use super::*;
use crate::commitment::{Blake3Merkle, verify_multiproof};

// Each stage reads the ends of the next stage's odd mask prefixes.
// The last prefix ends one earlier to leave the spare free.
const fn tails<const N: usize>(start: usize, lengths: &[usize]) -> [usize; N] {
    let mut out = [0; N];
    let mut k = 0;
    let mut i = 0;
    while i < lengths.len() {
        let end = MaskSchedule::COUNTS[start + i] - (start + i == 12) as usize;
        let mut j = end - lengths[i];
        while j < end {
            out[k] = (2 * j + 1) << i;
            j += 1;
            k += 1;
        }
        i += 1;
    }
    assert!(k == N);
    out
}

const TAPS: [&[usize]; 2] = [
    &tails::<56>(4, &[1, 32, 16, 7]),
    &tails::<38>(8, &[2, 20, 10, 5, 1]),
];

fn apply(s: usize, z: F128, word: &mut [F128]) {
    let w = STAGES[s].width();
    let c = PrecompR::new(z);
    for (j, &tap) in TAPS[s].iter().enumerate() {
        for lane in 0..w {
            let k = j * w + lane;
            word[k] = word[k].xor(c.mul(word[tap * w + lane]));
        }
    }
}

// Compute the ordinary deferred transpose, then add just the sparse
// correction. No unfolding or dense verifier coefficient vector.
fn dual(code: &Encoder, z: F128, pos: &[usize], weights: &[F128], folds: &[F128]) -> Row {
    let s = code.id as usize;
    let mut out = plain_transpose(code, pos, weights, folds);
    let lambda = eq_table_boolean(folds);
    let taps = TAPS[s];
    let mut low = vec![Z; taps.len()];
    for (&x, &a) in pos.iter().zip(weights) {
        let p = code.domain.coords(x, 0, 6);
        for (v, b) in low.iter_mut().zip(basis(&p, taps.len())) {
            *v = v.xor(a.mul_gf64(b));
        }
    }
    for (&tap, &a) in taps.iter().zip(&low) {
        let i = tap >> folds.len();
        out[i] = out[i].xor(z.mul(a).mul(lambda[tap % lambda.len()]));
    }
    out
}

fn examples(s: usize, trial: usize) -> Vec<usize> {
    let shape = STAGES[s];
    let mut v = vec![];
    let mut rng = Rng(trial as u64 + 908);
    while v.len() < shape.queries {
        let j = v.len();
        let x = match trial {
            0 => j,
            1 => shape.n() - 1 - j,
            2 => j * 1024,
            3 => j * 2,
            4 => j * 16,
            5 => j * 32,
            6 => j + 137 * 32,
            7 => j / 5 * 32 + j % 5,
            _ => rng.next() as usize % shape.n(),
        };
        if let Err(i) = v.binary_search(&x) {
            v.insert(i, x)
        }
    }
    v
}

fn check_encoder(key: &Key, rng: &mut Rng) {
    use std::{hint::black_box, time::Instant};
    for (s, taps) in TAPS.iter().enumerate() {
        let code = &key.encoders[s];
        let shape = code.shape;
        let w = shape.width();
        let mut word = rng.point(w * shape.k);
        let pos = examples(s, 19);
        let z = rng.field();
        let weights = rng.point(taps.len());
        let challenges = rng.point(4);
        let eq = eq_table_boolean(&challenges);
        let folded: Row = word.chunks_exact(w).map(|c| dot(c, &eq)).collect();
        let original = word.clone();
        apply(s, z, &mut word);
        let cap = code.commit(&word);
        let (leaves, path) = cap.open(code, &word, &pos);
        assert!(verify_multiproof::<Blake3Merkle>(
            code.id,
            shape.log_n,
            w,
            &cap.root(),
            &pos,
            &leaves,
            &path
        ));
        let vals: Row = leaves.chunks_exact(w).map(|c| dot(c, &eq)).collect();
        let mut direct = dual(code, z, &pos, &weights, &[]);
        assert_eq!(dot(&folded, &direct), dot(&vals, &weights));
        for (&x, &y) in pos.iter().zip(&vals) {
            let dense = basis(&code.domain.coords(x, 0, code.domain.tw.len()), shape.k);
            let mut sum = Z;
            for (j, &k) in taps.iter().enumerate() {
                sum = sum.xor(z.mul(folded[k]).mul_gf64(dense[j]));
            }
            for (a, b) in folded.iter().zip(dense) {
                sum = sum.xor(a.mul_gf64(b))
            }
            assert_eq!(y, sum);
        }
        let folds = rng.point(9 - 4 * s);
        for (i, &r) in folds.iter().enumerate() {
            fold_layer_in_place(&mut direct, r, false);
            assert_eq!(direct, dual(code, z, &pos, &weights, &folds[..=i]));
        }
        apply(s, z, &mut word);
        assert_eq!(word, original);
        let mut times = vec![];
        for _ in 0..31 {
            let start = Instant::now();
            for _ in 0..500 {
                apply(s, black_box(z), black_box(&mut word))
            }
            times.push(start.elapsed().as_nanos() / 500);
        }
        times.sort_unstable();
        println!(
            "stage {} basis update {} ns, verified root, openings and all deferred folds",
            s + 1,
            times[15]
        );
    }
}

pub fn run() {
    let masks = MaskSchedule::build();
    let key = Key::new(&[], &masks).unwrap();
    let mut rng = Rng(5910);
    check_encoder(&key, &mut rng);
    for trial in 0..20 {
        let pos = std::array::from_fn(|s| examples(s, trial));
        for mixed in [false, true] {
            let z = rng.field();
            let (a, weights) = super::observations(&key, &pos, rng.next(), mixed, false, Some(z));
            let mut v = vec![Z; TERMINAL];
            for (s, b) in a.stages.into_iter().enumerate().rev() {
                let code = &key.encoders[s];
                let indices = b.indices.clone();
                v = b.lift(code, &v).unwrap();
                let mut word = vec![Z; code.shape.k * code.shape.width()];
                for (&i, &x) in indices.iter().zip(&v) {
                    word[i] = x
                }
                if s < 2 {
                    assert_ne!(word[[897, 623][s]], Z);
                    apply(s, z, &mut word);
                } else {
                    let a = |d: usize, lane: usize| word[d * 32 + lane];
                    assert_ne!(a(11, 17).mul(a(12, 19)), a(11, 19).mul(a(12, 17)));
                }
                assert!(code.check_leaves(&word, &pos[s]));
            }
            assert_eq!(dot(&v, &weights), Z);
            assert_ne!(
                v[masks.marked_addresses().position(|i| i == 405504).unwrap()],
                Z
            );
        }
    }
    println!("40 square lifts and full hidden-leaf scans passed");
}

pub(super) fn adjust(block: &mut Block, s: usize, z: F128) {
    for form in &mut block.forms {
        for (j, &tap) in TAPS[s].iter().enumerate() {
            let i = block.indices.binary_search(&tap).unwrap();
            assert_eq!(block.indices[j], j);
            form[i] = form[i].xor(z.mul(form[j]));
        }
    }
}
pub(super) fn transpose(code: &Encoder, z: F128, pos: &[usize], weights: &[F128]) -> Row {
    dual(code, z, pos, weights, &[])
}
