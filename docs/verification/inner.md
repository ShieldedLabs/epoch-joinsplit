# Inner verification

Run `./check inner` to build and audit
[`Ironwood.Boundary.RecoveryInner.sound`](../../verification/Boundary/InnerSoundness.lean).
Fix a certified circuit, a Recovery statement and a packed assignment W
with the required public prefix before the experiment. For any adaptive
adversary in the clear tagged experiment, the theorem bounds the probability
that **both** of the following hold.

1. The verifier returns a linear claim ∑ qᵢ Wᵢ = v that holds on W.
2. The transfer read from that same W fails the Recovery JoinSplit spec.

The bound is the expected sum of the trial charges below, at most
(63 / 2¹³⁵) times the expected number of distinct trials. Rejection returns
no claim. The experiment assumes no commitment or continuation.

## How the reduction connects the two ends

Drift's `Scope.sound` invokes [`tagged_sound`](../../verification/Ironwood/Inner/Tagged.lean)
inside the Recovery reduction. The caller adds zero error (`caller_bounds`).
On the claim side, the public prefix and the equation give a valid tagged
output for W. In the other direction, [`Boundary.satisfies`](../../verification/Boundary/Circuit.lean)
translates the binary constraints, including the copy checks, to the certified
circuit. [`transferOfWitness_opens`](../../lean/Proofs/Recovery/Soundness.lean)
then proves the extracted transfer opens the statement.

`public_eq` proves equality of the verifier algorithms, including their oracle
queries. The verifier can use a dummy opening. `extract_eq` shows that the
extractor reads the transfer from the supplied witness. `reduction_sound`
exposes the resulting Drift reduction for composition.

## Connecting a continuation

[`Ironwood.Inner.packed_knowledge`](../../verification/Ironwood/Inner/Knowledge.lean)
handles any sound continuation that recovers the packed witness, preserves
the public bits and establishes the equation on the same ideal log.
Its bound includes the continuation's expected cost.

[Boundary.opens](../../verification/Boundary/Circuit.lean) connects the extracted
witness to a certified circuit. The Rust loader, layout and full byte
transcript still need to be related to that replay.

## Bounds

Let Q = 2¹²⁸, port_log = 7+s and packet_log = 7+s+t. The sampled high
coordinates are the s shared coordinates followed by the t gate-only ones.
For a violated copy constraint alone the bound tightens to s/Q. A violated
gate suffices otherwise. Neither the packet nor the skip charge adds a second
term for reuse of the point.

The last column uses the [Recovery configuration](../../src/composition/recovery.rs).
Recovery overrides the [generic inner preset](../../src/inner/mod.rs) for the
packet trial, raising its tag from four bits to five. Lean makes the same
override in [Composition.work](../../verification/Ironwood/Composition/Requests.lean).

| Distinct key | Admissible draw | Raw trial with b work bits | Inner tag bits b |
|---|---:|---:|---:|
| Packet | (s+t)/Q | (s+t)/(Q 2ᵇ) | 5 |
| Skip | 126/(Q−64) | 126/(Q 2ᵇ) | 8 |
| Sumcheck step | 2/(Q−1) | 2/(Q 2ᵇ) | 6 |
| Terminal mix | 1/Q | 1/(Q 2ᵇ) | 4 |
| Switch step | 1/Q | 1/(Q 2ᵇ) | 4 |

[`inner_knowledge`](../../verification/Ironwood/Inner/Concrete.lean) uses admissible draws.
[`tagged_knowledge`](../../verification/Ironwood/Inner/Tagged.lean) and `packed_knowledge`
use raw trials. [`price_eq`](../../verification/Ironwood/Inner/Bounds.lean) checks the second
formula for every key. Continuation keys, unused full-packet keys and inactive
levels cost zero to the inner reduction. Count all first queries by the
adversary and verifier, including abandoned attempts. Repeated keys reuse
the recorded answer. Never multiply a per-trial charge by just the number
of rounds in the submitted proof.

A raw key pairs the logical DriftLab request with an opaque history label
and a UInt64 nonce. A fresh reply contains an independent uniform b-bit tag
and a draw from the allowed answers plus one alternative per excluded point.
The verifier accepts only tag zero and an allowed answer. Labels are unrestricted
in the ideal experiment. This lets different histories or nonce choices try
the same logical request independently. It does not model byte-level hashing.
[`oneQuery`](../../verification/Ironwood/Inner/Certificate.lean) derives local bad events from
existing DriftLab soundness proofs by choosing a single deterministic request.
[`certified`](../../verification/Ironwood/Inner/Certified.lean) composes them, then
[`Attempts.sound`](../../verification/Ironwood/Inner/Attempts.lean) charges the raw log.

`inner_complete` holds for every admissible oracle. `tagged_complete` gives
either explicit exhaustion or a verified claim for the honest prover.
[`Attempts.abort_iff`](../../verification/Ironwood/Inner/Tagged.lean) characterizes exhaustion
by the absence of a legal, decodable candidate at a visited query in the
prover or replay. `tagged_complete_of_available` proves acceptance when
those queries have candidates.
For k independent fresh trials, n allowed answers and d exclusions,
`Attempts.exhausted` gives (1 − n/((n+d) 2ᵇ))ᵏ. This is a per-search formula.
The generic Rust prover tries only nonce zero with work disabled. With
positive work it can search up to but excluding `u64::MAX`. Exhaustion
reaches `expect` in the [prover channel](../../src/transcript.rs).
Recovery also has a separate [wire limit](../protocol/recovery.md#wire).
A successful search can still return a nonce that fails serialization.
The per-search formula alone gives no unconditional completeness guarantee.

## Correspondence

* [Tower](../../verification/Ironwood/Inner/Tower.lean), [Root](../../verification/Ironwood/Inner/Root.lean) and
  [Word](../../verification/Ironwood/Inner/Word.lean) certify the byte and word moduli,
  minimum byte root 0x033ce8beddc8a656, quadratic tower, low/high UInt64
  basis, trace dual and inverse Frobenius. `word_index` and `pack_coordinates`
  identify bit 128u+j. DriftLab proves both packing inverses.
* [Friendly](../../verification/Ironwood/Inner/Friendly.lean) and [Packet](../../verification/Ironwood/Inner/Packet.lean)
  prove the normalized tower weights, binary independence and shared draw
  bound. [Reduction](../../verification/Ironwood/Inner/Reduction.lean) composes that draw with
  the pinned skip, plain sumcheck, batch and seven-round switch.
* [Skip](../../verification/Ironwood/Inner/Skip.lean) proves equal nodal denominators, recovery
  of point 64 by parity, the off-grid formula and both coset cases.
  [Completeness](../../verification/Ironwood/Inner/Completeness.lean), [Sumcheck](../../verification/Ironwood/Inner/Sumcheck.lean)
  and [Terminal](../../verification/Ironwood/Inner/Terminal.lean) cover degree and coefficient
  recovery, the y=1 branch, filtered folds, reverse weights and terminal
  multilinear evaluation. DriftLab's contraction includes the copy term.
* [Switch](../../verification/Ironwood/Inner/Switch.lean) proves the offset recurrence, square
  weights and switched coefficients. [Profiles](../../verification/Ironwood/Inner/Profiles.lean)
  proves the trace-coordinate, direct, repeated-profile, subset-sum and
  adjoint identities using the basis multiplication tensor.
* [Replay](../../verification/Ironwood/Inner/Replay.lean) equates verifier output with weighted
  replay. `unmask_score` holds for arbitrary ciphertexts and pads at fixed
  challenges. It exposes the linear coefficients, λ = γe multiplying the
  terminal pad product, and the square of the weighted switch pads.

Run `./check inner` for the theorem and axiom audit. The production Rust
verifier still needs a full correspondence proof.
