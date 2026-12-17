//! Candidate honest-sender check. Input is a sorted distinct candidate.
//! Old block widths are 16 and 32. No restriction on the final sample.
use super::*;

pub fn accept(stage: usize, positions: &[usize]) -> bool {
    if stage == 2 {
        return true;
    }
    let d = 2 << stage;
    let mut repeats = 0;
    for pair in positions.windows(2) {
        let diff = pair[0] ^ pair[1];
        if diff < d {
            return false;
        }
        repeats += usize::from(diff < 8 * d);
    }
    repeats <= 2
}

// Uniform and clustered candidates. Keep the sorted arrays valid, even for
// deliberately adversarial repetitions. This is a stress test, not a sampler.
fn sample(s: usize, case: usize, trial: usize, rng: &mut Rng) -> Vec<usize> {
    let w = [16, 32, 1][s];
    let d = [2, 4, 1][s];
    let shape = STAGES[s];
    let mut v = vec![];
    for _ in 0..500 {
        let i = v.len();
        if i == shape.queries {
            return v;
        }
        let x = match case {
            0 => rng.next() as usize % shape.n(),
            1 => i * w * (1 << (trial % 5)) + trial % w,
            _ if s == 2 => i + trial,
            8 => w * (i + 128) + (i * trial) % w,
            4 | 7 if i < 4 => (i / 2 + trial) * w + (i % 2) * d,
            4 => (i - 2 + trial) * w + trial % w,
            2 | 3 | 5 | 6 if i < 3 => w * trial + i * d,
            6 | 7 => rng.next() as usize % shape.n(),
            _ => {
                (i - 2 + trial) * w
                    + match case {
                        2 => trial % w,
                        3 => rng.next() as usize % w,
                        5 => (trial * i) % w,
                        _ => unreachable!(),
                    }
            }
        };
        if let Err(k) = v.binary_search(&x) {
            v.insert(k, x);
            if !accept(s, &v) {
                v.remove(k);
            }
        }
    }
    panic!("stress generator stalled");
}

// Expect precisely one redundant field for each reading whose entire
// small interpolation band is open on the next domain.
fn redundant(x: usize, width: usize, next: &[usize]) -> bool {
    let i = x / width;
    if i >= 16 {
        return false;
    }
    let lo = if i == 0 { 0 } else { 1 << i.ilog2() };
    (lo..(2 * lo).max(1)).all(|j| next.contains(&j))
}

// Probe each stage at fixed exit, keeping all side equations. Dropping
// public duplicates here is only for diagnosis. ranks() independently
// replays the full system including the duplicates.
fn joint(key: &Key, pos: &[Vec<usize>; 3], seed: u64) -> usize {
    let (mut audit, _) = observe(key, pos, seed, false, false);
    let mut lost = 0;
    for (s, b) in audit.stages.iter_mut().enumerate() {
        let code = &key.encoders[s];
        let w = code.shape.width();
        if s > 0 {
            for (j, &x) in pos[s - 1].iter().enumerate().rev() {
                if redundant(x, w, &pos[s]) {
                    b.forms.remove(j);
                    lost += 1;
                }
            }
        }
        let unit = |address| {
            let mut f = vec![Z; b.indices.len()];
            f[b.indices.binary_search(&address).unwrap()] = F128::ONE;
            f
        };
        let (rest, lift) = reduce(b, code, vec![], false);
        assert!(rest.is_empty(), "joint rank, stage {}", s + 1);
        let lift = lift.unwrap();
        if s == 2 {
            let reserved = 405504 >> 8;
            assert!(reduce(b, code, vec![unit(reserved)], false).0.is_empty());
            let mut rng = Rng(seed ^ 247);
            let v = lift.kernel(&vec![Z; TERMINAL], &mut || rng.field());
            assert_ne!(v[b.indices.binary_search(&reserved).unwrap()], Z);
            let high = (11..13)
                .map(|j| {
                    lift.lanes[1..]
                        .iter()
                        .filter(|a| a.len() == 13)
                        .map(|a| v[a[j]])
                        .collect()
                })
                .collect();
            assert!(independent(high), "terminal movement");
        } else {
            // Change the first fresh pair (U+V, (1+r)U+rV) to (U+V,V).
            // Replace the slope by a shortest lane’s leading coefficient.
            // Full rank after replacing U+V by that leader means it responds
            // to U, or we already have a free direction moving the leader.
            let slope = b.forms.len() - [44, 50][s] + [4, 10][s];
            let projected = slope + 6;
            let leader = [897, 623][s];
            let old = std::mem::replace(&mut b.forms[slope], unit(leader));
            axpy(&mut b.forms[projected], F128::ONE.xor(b.folds[0]), &old);
            assert!(
                reduce(b, code, vec![], false).0.is_empty(),
                "response, stage {}",
                s + 1
            );
        }
    }
    lost
}

pub fn run() {
    use std::{hint::black_box, time::Instant};
    let masks = MaskSchedule::build();
    let key = Key::new(&[], &masks).unwrap();
    let mut rng = Rng(147);
    let mut accepted = vec![];
    let mut singular = 0;
    for case in 0..9 {
        for trial in 0..12 {
            let pos = std::array::from_fn(|s| sample(s, case, trial, &mut rng));
            let lost = joint(&key, &pos, 8476 + trial as u64);
            singular += usize::from(lost > 0);
            let (m, f, moves) = ranks(&key, &pos, 8476 + trial as u64, trial % 2 == 0);
            println!("{case} {trial} {m} {f} {moves}, predicted {}", 2247 - lost);
            assert_eq!((m, f, moves), (2247 - lost, 2247 - lost, true));
            accepted.push(pos);
        }
    }
    println!(
        "{} joint and full comparisons, {singular} with redundant fields",
        accepted.len()
    );
    let mut ns = vec![];
    for _ in 0..21 {
        let start = Instant::now();
        for _ in 0..1000 {
            for p in &accepted {
                black_box(accept(0, black_box(&p[0])) && accept(1, black_box(&p[1])));
            }
        }
        ns.push(start.elapsed().as_nanos() as f64 / (1000 * accepted.len()) as f64);
    }
    ns.sort_by(f64::total_cmp);
    println!(
        "Two sorted scans: median {:.1} ns, p10 {:.1}, p90 {:.1}",
        ns[10], ns[2], ns[18]
    );
}
