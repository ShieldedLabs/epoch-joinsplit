//! The packed inner proof and blinded bridge replies.
use super::Responses;
use crate::codec::{WireReader, pow_nonce_bytes, push_f128, push_nonce};
use crate::field::F128;
use crate::inner::skip::SKIP_LANES;
use crate::inner::{FROB_ROUNDS, InnerCts, InnerNonces, InnerPowConfig, InnerProof};
use crate::sumcheck::RoundPoly;
pub(super) fn write_inner(
    out: &mut Vec<u8>,
    packet_log: usize,
    inner_pow: InnerPowConfig,
    inner: &InnerProof,
    responses: &Responses,
) -> Result<(), String> {
    // 1. `InnerProof`:
    for &v in &inner.cts.skip {
        push_f128(out, v);
    }
    if inner.cts.sumcheck.len() != packet_log || inner.nonces.sumcheck_nonces.len() != packet_log {
        return Err("Inner sumcheck length mismatch".into());
    }
    for rp in &inner.cts.sumcheck {
        push_f128(out, rp.g1);
        push_f128(out, rp.g2);
    }
    push_f128(out, inner.cts.m_a);
    push_f128(out, inner.cts.m_b);
    for &v in &inner.cts.frob {
        push_f128(out, v);
    }

    push_nonce(
        out,
        inner.nonces.init_nonce,
        pow_nonce_bytes(inner_pow.init_pow_bits, u64::MAX),
    )?;
    push_nonce(
        out,
        inner.nonces.skip_nonce,
        pow_nonce_bytes(inner_pow.skip_pow_bits, u64::MAX),
    )?;
    let sc_w = pow_nonce_bytes(inner_pow.sumcheck_pow_bits, u64::MAX);
    for &n in &inner.nonces.sumcheck_nonces {
        push_nonce(out, n, sc_w)?;
    }
    push_nonce(
        out,
        inner.nonces.rlc_nonce,
        pow_nonce_bytes(inner_pow.rlc_pow_bits, u64::MAX),
    )?;
    let fb_w = pow_nonce_bytes(inner_pow.frob_pow_bits, u64::MAX);
    for &n in &inner.nonces.frob_nonces {
        push_nonce(out, n, fb_w)?;
    }

    push_f128(out, responses.x);
    push_f128(out, responses.y);
    Ok(())
}

fn read_array<const N: usize>(r: &mut WireReader<'_>) -> Result<[F128; N], &'static str> {
    let mut fields = [F128::ZERO; N];
    let mut i = 0;
    while i < N {
        fields[i] = r.read_f128()?;
        i += 1;
    }
    Ok(fields)
}

fn read_rounds(r: &mut WireReader<'_>, count: usize) -> Result<Vec<RoundPoly>, &'static str> {
    let mut rounds = Vec::with_capacity(count);
    while rounds.len() < count {
        let [g1, g2] = read_array(r)?;
        rounds.push(RoundPoly { g1, g2 });
    }
    Ok(rounds)
}

fn read_round_nonces(
    r: &mut WireReader<'_>,
    count: usize,
    width: usize,
) -> Result<Vec<u64>, &'static str> {
    let mut nonces = Vec::with_capacity(count);
    while nonces.len() < count {
        nonces.push(r.read_nonce(width)?);
    }
    Ok(nonces)
}

fn read_frob_nonces(
    r: &mut WireReader<'_>,
    width: usize,
) -> Result<[u64; FROB_ROUNDS], &'static str> {
    let mut nonces = [0; FROB_ROUNDS];
    let mut i = 0;
    while i < FROB_ROUNDS {
        nonces[i] = r.read_nonce(width)?;
        i += 1;
    }
    Ok(nonces)
}

pub(super) fn read_inner(
    r: &mut WireReader<'_>,
    packet_log: usize,
    inner_pow: InnerPowConfig,
) -> Result<(InnerProof, Responses), &'static str> {
    let skip = read_array::<{ SKIP_LANES - 1 }>(r)?;
    let sumcheck = read_rounds(r, packet_log)?;
    let m_a = r.read_f128()?;
    let m_b = r.read_f128()?;
    let frob = read_array::<FROB_ROUNDS>(r)?;

    let init_nonce = r.read_nonce(pow_nonce_bytes(inner_pow.init_pow_bits, u64::MAX))?;
    let skip_nonce = r.read_nonce(pow_nonce_bytes(inner_pow.skip_pow_bits, u64::MAX))?;
    let sc_w = pow_nonce_bytes(inner_pow.sumcheck_pow_bits, u64::MAX);
    let sumcheck_nonces = read_round_nonces(r, packet_log, sc_w)?;
    let rlc_nonce = r.read_nonce(pow_nonce_bytes(inner_pow.rlc_pow_bits, u64::MAX))?;
    let fb_w = pow_nonce_bytes(inner_pow.frob_pow_bits, u64::MAX);
    let frob_nonces = read_frob_nonces(r, fb_w)?;

    let inner = InnerProof {
        cts: InnerCts {
            skip,
            sumcheck,
            m_a,
            m_b,
            frob,
        },
        nonces: InnerNonces {
            init_nonce,
            skip_nonce,
            sumcheck_nonces,
            rlc_nonce,
            frob_nonces,
        },
    };

    let responses = Responses {
        x: r.read_f128()?,
        y: r.read_f128()?,
    };
    Ok((inner, responses))
}
