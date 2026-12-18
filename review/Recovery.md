# Recovery on one typed oracle

<!-- recovery-session -->

Start at [loadSession](../verification/Review/Load.lean). A successful
certificate check supplies one circuit for extraction, honest acceptance
and simulation. The verifier, sender and observer share a typed random
oracle. A repeated query reuses its answer, including for raw commitment
compression. The native certificate checker and file reads remain trusted.

**What to read**

1. Follow `Secure` to the verifier, the extractor's inputs, and the
   specification of a valid transfer for the submitted bytes.
2. In [RankSession](../verification/Review/RankSession.lean), read
   `Guarantees`, then `failure` and `session`. Both use the same
   [public rank check](../review/Guarded.md) on the three multiproofs.
   The sender withholds the proof on failure. The verifier is unchanged.
3. Compare `session` with `simulate`. Follow `published` to `sample`
   for the inner and bridge searches and to `pathSim` for the outer proof.
   The final term in `simulate` covers every refusal.

**Extraction.** For each layout, one extractor works for every adaptive
prover. The probability of acceptance without extracting a transfer
opening the submitted bytes is at most **q / 2¹²⁸ + 4q(q + 1) / 2²⁵⁶**.
Here q bounds all prover and verifier calls. The extractor sees the public
bytes, verifier exits and compression log. Its circuit costs at most 2⁵⁴
abstract units, excluding verification and the initial scan to index the log.

**Honest acceptance.** Fix a covering placement and a satisfying circuit
witness. For one attempt with fresh private seeds, mask, identifier and
oracle, the probability of refusal or verifier rejection is at most
**9.216%**. This upper bound includes position rank failure. There is no
retry or conditioning on success.

**Zero knowledge.** Fix the statement, placement and satisfying witness
before the observer starts. It can keep arbitrary state across two phases
and make up to 2⁶³ adaptive calls in total. Between phases it receives the
session identifier and either a proof or a refusal. The difference in
positive response probabilities is at most **3560 / 2¹²⁸**. The simulator
uses public inputs only. It runs the observer's first phase on the
simulated oracle before giving it the outcome.

**How the simulator works**

For each identifier the public procedure samples the inner ciphertext
and two responses, replays the searches including unsuccessful trials,
and forms the outer equation. It masks a public solution, simulates the
three commitment trees and reconstructs the full proof. It binds the
search histories to the first commitment and its entry evaluations.
Subsequent queries on a released proof see the populated cache.

`published` counts joint release and a positive observation. With the
always-true observer it gives `mass`, the probability of publication.
The remaining probability returns a refusal with a fresh oracle for
both observer phases. Repeated queries reuse their answers across
phases. Lean proves that `mass` lies in [0, 1].

| Part of the comparison | Bound in units of 2⁻¹²⁸ |
| --- | ---: |
| [Release and a positive observation](../verification/Review/RankRelease.lean) | 1635 |
| [Effect of hiding the proof on refusal](../verification/Review/RankRefusal.lean) | 1925 |

The refusal bound needs special care because the observer knows the
identifier. Its queries can run before the sender when the proof is
hidden. [Three masked constant coefficients](../verification/Review/LeafEntropy.lean)
make each leaf hard to predict. Following the leftmost path gives a
[bound on guessing the first stamp](../verification/Review/RootFresh.lean)
of 2⁻¹²⁸ even for a fixed identifier. This bounds the effect of those
queries on the [publication probability](../verification/Review/RankRate.lean).

**Scope**

With no rank check, the [original sender](../verification/Review/RecoveryComplete.lean)
has an honest failure bound of 289 / 2¹²⁸ + n / 2²⁵⁶ for any n prior
calls and fixed private seeds and mask. Its release-only simulation
bound is 9.216%. See `target/recovery-attempt.md` for this comparison and
the exact simulation of both searches at a fixed entry.

If prior answers determine sender inputs, the [challenge comparison](../verification/Review/RecoveryObserver.lean)
still holds. That comparison retains the witness. Full simulation for
adaptively chosen sender inputs and construction of a satisfying witness
for every valid transfer remain open.

<!-- Contents -->
