# Recovery extraction and honest acceptance

<!-- recovery-complete -->

A successful load gives one certified circuit. Both claims use the same
high-level verifier and typed random oracle. Repeating a query reuses its
answer. The native certificate check and file reads are trusted.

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

**Adaptive observer.** The separate [challenge replacement theorem](../verification/Review/RecoveryObserver.lean)
allows prior queries to determine the statement, witness and placement.
The observer receives the identifier and either the full proof or a refusal.
It can keep querying the populated oracle. Replacing all structured sender
draws with independent samples changes its positive response probability by
at most q₀ / 2²⁵⁶ for q₀ prior calls. Both experiments keep the shared
compression oracle and use the witness. See `target/recovery-observer.md`.

**Scope.** Acceptance starts from a satisfying assignment. Constructing
one for every valid transfer remains open. This prover has no public rank
guard. The [guarded outer simulation](../review/Guarded.md) fixes the inner
and bridge challenges. Full typed-oracle simulation remains open.

<!-- Contents -->
