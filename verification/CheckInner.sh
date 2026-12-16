#!/bin/bash
# Read-only Rust fixture adapter. Generate fresh cross-language inputs under Lake's cache.
set -eu
cd "$(dirname "$0")"
build="$PWD/.lake/inner-vector"
mkdir -p "$build"
cargo build --manifest-path ../Cargo.toml --target-dir "$build" --locked --release --lib
rustc - --edition=2024 -C target-cpu=native -C opt-level=2 -C lto=thin \
  --extern epoch_joinsplit="$build/release/libepoch_joinsplit.rlib" \
  -L dependency="$build/release/deps" -o "$build/draw" <<'RS'
use epoch_joinsplit::{F128, field::gf8::Gf8Tower, inner::*, r1cs::*, transcript::ChainedChannel};
fn field(a: F128) { println!("{}", (a.lo() as u128) | ((a.hi() as u128) << 64)); }
// Probe every binary basis vector through the forward evaluator. This
// avoids using the transpose, profile tables or switch to generate inputs.
fn columns(c: &CircuitLayout) {
    let mut input = vec![0u64; c.num_words()];
    let mut a = vec![0; c.num_packets()];
    let mut b = a.clone();
    let mut d = a.clone();
    let mut copy = vec![0; c.num_ports()];
    println!("{}", c.port_log);
    println!("{}", input.len()*64);
    for j in 0..input.len()*64 {
        input[j/64] = 1 << (j%64);
        c.eval_abc_into(&input, &mut a, &mut b, &mut d, false);
        for (v,port) in copy.iter_mut().zip(c.ports.iter()) {
            *v = circuit::eval_port(&input, port);
        }
        input[j/64] = 0;
        let values = a.iter().chain(&b).chain(&d).chain(&copy);
        println!("{}", values.clone().map(|x| x.count_ones()).sum::<u32>());
        for (k,&word) in values.enumerate() {
            let mut x = word;
            while x != 0 {
                println!("{}", 64*k+x.trailing_zeros() as usize);
                x &= x-1;
            }
        }
    }
}
fn main() -> Result<(), String> {
    let kernel = KernelCircuit::load("../tests/fixtures/batch.iwk")?;
    let c = kernel.layout();
    let private = [0x56u8; 8].into_iter().chain([0x9b; 8]).collect::<Vec<_>>();
    let mut words = vec![0; c.num_words()];
    kernel.fill(&[1, 0x1212121212121212], &private, &mut words)?;
    let w = pack_witness_f128(&words);
    let m = c.packet_log as usize;
    let pads = InnerPads::from_seed(m, &[43; 32]);
    println!("{}", Gf8Tower::global().alpha_8);
    for v in Gf8Tower::global().y_friendly {field(v);}
    for v in epoch_joinsplit::field::GaloisTables::global().tau {field(v);}
    columns(c);
    for pow in [InnerPowConfig::NONE, InnerPowConfig::TARGET_128] {
        let mut ch = ChainedChannel::new([96;32]);
        let out = prove_inner(c, WitnessView::dense(&w), &pads, pow, &mut ch);
        let y = &out.chals;
        let mut check = ChainedChannel::new([96;32]);
        assert_eq!(verify_inner_transcript(m,&out.proof,pow,&mut check), Ok(y.clone()));
        assert_eq!(check.state(),ch.state());
        let p = &out.proof;
        let n = &p.nonces;
        println!("{m}");
        for nonce in [n.init_nonce,n.skip_nonce].into_iter().chain(n.sumcheck_nonces.iter().copied())
          .chain([n.rlc_nonce]).chain(n.frob_nonces) {println!("{nonce}");}
        for c in [&p.cts,&p.cts.unmask(&pads)] {
            for x in c.skip {field(x);}
            for r in &c.sumcheck {field(r.g1); field(r.g2);}
            field(c.m_a); field(c.m_b);
            for x in c.frob {field(x);}
        }
        for &v in &y.y_outer {field(v);}
        field(y.z_skip);
        for &v in &y.x_sum {field(v);}
        field(y.beta); field(y.gamma); field(y.delta);
        for v in y.rho {field(v);}
        for x in ch.state().chunks_exact(16) {println!("{}",u128::from_le_bytes(x.try_into().unwrap()));}
        field(out.v_final_honest);
        assert_eq!(out.coefficients().len(),w.len());
        println!("{}",w.len());
        for (&a,&b) in w.iter().zip(out.coefficients()) {field(a); field(b);}
    }
    Ok(())
}
RS
"$build/draw" > "$build/input"
lake env lean -c "$build/check.c" CheckInner.lean
lake env leanc -O3 -o "$build/check" "$build/check.c"
"$build/check" "$build/input"
