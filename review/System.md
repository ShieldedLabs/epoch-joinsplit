# Recovery security on one typed oracle

<!-- recovery-system -->

Start with [System.Secure](../verification/Review/System.lean). A successful
check returns the binary matrices, one public placement, a sender and
a verifier. In the games
`O` gives the answer type for each oracle key, `P` is the proof type and
`raw` selects the compression history. The result fixes them to
`Online.Oracle`, `Boundary.Reference.Proof` and `Online.raw`.
The same verifier appears in extraction and acceptance.

1. **Extraction** (`knowledge`). For each layout, one extractor works for every adaptive
   prover. Follow `Knowledge` to `FailureBound`. The probability of
   acceptance without recovering a transfer that opens the submitted
   200 bytes is at most **q / 2¹²⁸ + 4q(q + 1) / 2²⁵⁶**. Count prover
   and verifier calls together. The extractor receives the statement,
   verifier exits and compression history. Its circuit costs at most 2⁵⁴
   abstract units, excluding verification and initial log indexing.
2. **From equations to a transfer** (`sound`). Every assignment satisfying
   `Key.Satisfies` gives an opening of the same bytes under `Security.Opens`.
3. **From a transfer to equations** (`complete`). Every valid opening gives an assignment
   satisfying the public prefix, every gate equation and every copy parity
   on that same key, even after clearing pairs absent from the returned
   placement. The prefix is a 64-bit one followed by the statement.
4. **Acceptance** (`acceptance`). The placement clears unallocated witness pairs.
   If the remaining bits satisfy the equations, one fresh attempt fails
   with probability at most **9.216%**. `System.failure` counts both
   refusal and verifier rejection on the sender's oracle history.
   `System.Secure.honest` combines `complete` and `acceptance`. A valid opening
   suffices and the same placement works for every opening.
5. **Zero knowledge** (`zeroKnowledge`). The observer can query first and use its state to
   choose the placement, statement and witness. Every state must select
   valid inputs. It keeps that state, learns the identifier and sees a proof
   or refusal. With at most 2⁶³ calls across both phases, its probability
   of returning true changes by at most **3561 / 2¹²⁸**.

The [placement rules](../verification/Boundary/Placement.lean) require
every pad and helper to be present. Occupied addresses must be distinct
and avoid public and mask positions. `ofCheck` proves these rules for
every table the checker accepts.

The simulator is chosen before the observer. It receives the placement,
statement, prior oracle history and identifier. Read `Sampler.draw` and
`Sampler.run` to see when the observer resumes. A finite draw returns
either a proof with a table preserving every prior answer or a refusal
with the original table. The existence proof gives no runtime bound.

**Where to stop**

Start with **Games**. The **Equations** chapter contains every definition
needed to read `Key.Satisfies`. The witness builder,
placement checker and circuit certificate stay outside the statement.
At `Cost`, follow the separate extractor budget.
At `Security.Opens`, the **Specification** chapter gives the original
transfer and hash rules. The **Recovery** chapter fixes the proof type
and typed oracle. Check which messages share a key, what a
fresh query returns and which log entries reach the extractor. The
verifier algorithm and the Orchard arrays have separate sections.
The [audit](../verification/AuditReview.lean) skips theorem proofs,
standard libraries and the bodies of finite enumerations and equality
decisions. It checks the axioms separately. Open `target/system-paths.md`
to see both the full depth and where each new chain meets a definition
already covered.

The native certificate checker and file reads remain trusted. The typed
oracle has separate structured and compression domains.

To check the algorithm identity, open `target/system-verifier.md`.
`loadVerifier` also proves that the returned verifier equals
[verify](../verification/Review/Verifier.lean) on the returned key.
`loadSystem` keeps the same result and drops that equality proof.

For the concrete sender and simulator see the [algorithm review](../review/Recovery.md).
In [System.lean](../verification/Review/System.lean), `satisfies_iff` proves
equivalence to the packed circuit and `recovery_packed` recovers the same
sender for covering placements. `recovery_failure` and `recovery_real`
connect the two experiments. [simulate_eq](../verification/Review/Publication.lean)
identifies the simulator's score for every continuation.

<!-- Contents -->
