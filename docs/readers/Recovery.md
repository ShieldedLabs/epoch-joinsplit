# RSM3 · Recovery algorithms on one typed oracle

<!-- recovery-session -->

For the security statement alone, start with [loadSystem](System.md).
This reader follows [loadSession](../../verification/Review/Load.lean) through
the sender, verifier and simulation algorithms. A successful
certificate check supplies one circuit for extraction, honest acceptance
and simulation. The verifier, sender and observer share a typed random
oracle. A repeated query reuses its answer, including for raw commitment
compression. The native certificate checker and file reads remain trusted.

**What to read**

1. Follow `Secure` to the verifier, the extractor's inputs, and the
   specification of a valid transfer for the submitted bytes.
2. In [the guarded session](../../verification/Review/Rank/Session.lean), read
   `Guarantees`, then `failure` and `guarded`. Both use the same
   [public rank check](Guarded.md) on the three multiproofs.
   The sender withholds the proof on failure. The verifier is unchanged.
3. Compare [`RecoveryObserver.view`](../../verification/Review/Simulation/RecoveryObserver.lean)
   with the last line of `Guarantees`. Both run `start` to get an oracle
   history and observer state. Only the real sender receives the witness.
   Follow `simulate` through `published` to `sample` for the two searches
   and `pathSim` for the outer proof.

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

**Zero knowledge.** The observer queries the oracle and uses the answers
to choose a statement, placement and witness. Every possible first-phase
state must select a covering placement and satisfying witness. The observer
keeps its state and receives the identifier and either a proof or a
refusal. The first phase's call bound plus a uniform bound for the second
phase may total up to 2⁶³. The [difference in positive response probabilities](../../verification/Review/Rank/Simulation.lean)
is at most **3561 / 2¹²⁸**. For sender inputs fixed before the first call,
`Rank.adaptive` retains the tighter 3560 / 2¹²⁸ bound.

**How the simulator works**

For each identifier the public procedure samples the inner ciphertext
and two responses, replays the searches including unsuccessful trials,
and forms the outer equation. It masks a public solution, simulates the
three commitment trees and reconstructs the full proof. It binds the
search histories to the first commitment and its entry evaluations.
On release, [`resumeLog`](../../verification/Review/Challenges/FieldGame.lean)
keeps the structured answers and installs the compression history,
which already includes the observer's earlier compression calls.
The observer continues on this single typed oracle.

`published` counts joint release and a positive observation. With the
always-true observer it gives `mass`, the probability of publication.
The remaining probability returns a refusal and resumes the observer
on its prior history. Both branches preserve every prior answer.
Lean proves that `mass` and the total simulated probability lie in
[0, 1] for every history.

| Part of the comparison | Bound in units of 2⁻¹²⁸ |
| --- | ---: |
| [Release and a positive observation](../../verification/Review/Rank/Release.lean) | 1635 |
| [Effect of hiding the proof on refusal](../../verification/Review/Rank/Refusal.lean) | 1925 |
| [Prior oracle history](../../verification/Review/Simulation/PriorCharge.lean) | 1 |

For n prior calls, reusing structured challenges costs at most n / 2²⁵⁶.
A compression collision or a correct guess of a future digest in the
prior history costs at most 2n(n + 1) / 2²⁵⁶. On such a history both
scores still lie in [0, 1], so the comparison pays this cost once.
Together these terms are at most 1 / 2¹²⁸ for n ≤ 2⁶³.

The refusal bound needs special care because the observer knows the
identifier. Its queries can run before the sender when the proof is
hidden. [Three masked constant coefficients](../../verification/Review/Commitment/LeafEntropy.lean)
make each leaf hard to predict. Following the leftmost path gives a
[bound on guessing the first stamp](../../verification/Review/Commitment/RootFresh.lean)
of 2⁻¹²⁸ even for a fixed identifier. This bounds the effect of those
queries on the [publication probability](../../verification/Review/Rank/Rate.lean).

**Scope**

With no rank check, the [original sender](../../verification/Review/Sender/RecoveryComplete.lean)
has an honest failure bound of 289 / 2¹²⁸ + n / 2²⁵⁶ for any n prior
calls and fixed private seeds and mask. Its release-only simulation
bound is 9.216%. See `target/recovery-attempt.md` for this comparison and
the exact simulation of both searches at a fixed entry.

The honest acceptance theorem starts with a satisfying circuit witness
and a fresh oracle. [Circuit completeness](../verification/circuit.md)
supplies the witness for every valid opening.

<!-- Contents -->
