//! Deterministic xorshift inputs for unit tests. Each test owns its seed.

use crate::F128;

pub(crate) fn prng_u64(state: &mut u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

pub(crate) fn prng_f128(state: &mut u64) -> F128 {
    F128::new(prng_u64(state), prng_u64(state))
}
