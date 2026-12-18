# Recovery on one typed oracle

<!-- recovery-attempt -->

Start at [`loadAttempt`](../verification/Review/Load.lean). One successful
load supplies the circuit for all four claims. The high-level verifier
shares a typed random oracle with the prover and observer. Repeating a
query reuses its answer. The native certificate check and file reads are
trusted.

**Extraction.** For each layout, one extractor works for every adaptive
prover. The probability that the verifier accepts and the extractor fails
to recover a transfer opening the submitted bytes is at most
q / 2¹²⁸ + 4q(q + 1) / 2²⁵⁶.
Here q bounds all prover and verifier calls. The extractor sees the public
bytes, verifier exits and compression log. Its circuit costs at most 2⁵⁴ abstract
units, excluding verification and the initial scan to index the log.

**Honest acceptance.** Start with any satisfying circuit witness and a
checked placement covering the circuit. Fix the private pads, helpers and
mask. Average over a uniform session identifier and fresh oracle answers.
For any prior log of length n the probability of refusal or rejection is
at most **289 / 2¹²⁸ + n / 2²⁵⁶**.

| Where an attempt can fail | Charge in units of 2⁻¹²⁸ |
| --- | ---: |
| Packet, skip, 21 sumcheck rounds, mix and seven Frobenius rounds exhaust a nonce search | 31 |
| Zero response challenge, exhausted bridge search or zero winning multiplier | 3 |
| Outer folds and openings | 255 |

The session identifier accounts for the separate n / 2²⁵⁶ term.
Start at `Complete`, follow `prove` through the three commitments and
compare the proof with `check`. The inner ciphertext and nonces are
generated during the attempt. The verifier reconstructs the challenge tape.

**Simulation of one attempt.** Start with an empty oracle history.
The observer sees a fresh session identifier and either the full proof or
a refusal. It may keep querying the same oracle, with a limit of 2⁶³ calls
after a release. The [public simulator](../verification/Review/RecoveryPrivacy.lean)
needs the statement, circuit and placement. It needs no witness or
prescribed challenges.

Follow `Prefix.Simulation` from `observation` to `simulator`.

1. Sample a ciphertext and two response scalars. Run the inner searches,
   draw the response challenge and mixing scalars, and run the bridge
   work search. Preserve failed trials and reject zero challenges.
2. Form the public equation from these responses. Mask a public solution.
   Simulate the three commitment trees and use the field disclosure to
   reconstruct the proof, including the weighted sum and winning nonce.
3. Bind both search histories to the first commitment and its entry
   evaluations. Answer subsequent queries from the populated cache,
   drawing fresh answers for new keys.

The simulated score counts a positive response only on release. The real
score also counts positive responses on refusal. Neither experiment
conditions on success. The difference is at most **9.216%**. The proof
charges 289 / 2¹²⁸ for real refusals, 1635 / 2¹²⁸ for the other simulation
losses and the [position rank bound](../review/Guarded.md). The rank term
dominates. This bound is too loose for cryptographic zero knowledge.

**Exact simulation at a fixed entry.** In `Prefix.Private`, fix the
stamp, entry evaluations, mask and any prior cache before sampling
private pads and helpers. The [two searches](../verification/Review/PrefixObserver.lean)
give exactly the same observation probability with or without a witness.
This includes refusal and adaptive follow-up calls. The actual commitment
depends on the private seeds, so the full proof uses a separate change of
variables before building the trees.

**Adaptive inputs.** Prior answers may determine the statement, witness
and placement in the [challenge comparison](../verification/Review/RecoveryObserver.lean).
Replacing structured sender draws costs at most q₀ / 2²⁵⁶ for q₀ prior
calls. See `target/recovery-observer.md`. Replacing both searches as well
costs at most [2q₀ / 2²⁵⁶](../verification/Review/RecoveryHybrid.lean)
in total. This comparison retains the witness in the outer word.

**Open work.** Extend the full simulation to prior queries, simulate
refusals directly and integrate the public rank guard. The guarded
outer result still fixes the inner tape and bridge scalars. Constructing
a satisfying assignment for every valid transfer also remains open.

<!-- Contents -->
