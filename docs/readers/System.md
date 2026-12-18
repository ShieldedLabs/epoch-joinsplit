# RSM3 · Recovery security on one typed oracle

<!-- recovery-system -->

A successful check returns one key, a public placement, a sender and a
verifier. Read `System.Secure` first. Its five fields use the same system.
The result fixes the oracle `O` to `Online.Oracle`, the proof type `P` to
`Boundary.Reference.Proof` and the compression history to `Online.raw`.

<!-- Contents -->

**What to check**

1. **Knowledge.** For each layout, one extractor works for every adaptive
   prover. Acceptance without recovering a transfer that opens the submitted
   200 bytes has probability at most **q / 2¹²⁸ + 4q(q + 1) / 2²⁵⁶**.
   Count prover and verifier calls together. Check `FailureBound` and
   `Cost`. The extractor receives the statement, verifier exits and
   compression history. Its circuit costs at most 2⁵⁴ abstract units,
   excluding verification and initial log indexing.
2. **Soundness.** Every assignment satisfying `Key.Satisfies` gives a valid
   opening of the same bytes. Check the leading 64-bit one, the public
   statement, all gate equations and all copy parities.
3. **Completeness.** Every valid opening gives a satisfying assignment
   even after clearing the private pairs absent from the returned placement.
   The same placement works for all openings.
4. **Acceptance.** For any placement and witness satisfying those retained
   equations, one fresh attempt fails with probability at most **9.216%**.
   Check that `System.failure` counts refusal and verifier rejection and
   that verification continues on the sender's oracle history.
5. **Zero knowledge.** An observer can query first, use its state to choose
   valid inputs, then query again after seeing the identifier and either
   a proof with all three commitments or a refusal. Every first-phase state
   must select valid inputs. With at most 2⁶³ calls across the two phase
   bounds, the probability of returning true changes by at most
   **3561 / 2¹²⁸**.

The simulator is fixed before the observer. It gets the placement,
statement, prior history and identifier. Check `Sampler.draw` and
`Sampler.run`. A finite draw returns a proof with a table preserving
every prior answer or a refusal with the original table. The theorem
gives no simulator runtime bound.

**Scope of the review**

Lean follows definitions in the result type, including inferred arguments
and instances. It checks the proof terms separately. The reader omits
library foundations and the bodies of finite enumerations and equality
decisions, whose results are unique. It includes the protocol library.
The witness builder, placement search, certificate checker and concrete
sender and simulator implementations stay outside the result type.

The native certificate check and file reads remain trusted. The typed
oracle has separate structured and compression domains. These claims
cover neither the Rust implementation nor concrete hash security.
