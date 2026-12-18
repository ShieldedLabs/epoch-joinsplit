# Recovery with a public rank check

Start with the [checked contract](../verification/Review/Load.lean).
It puts Recovery extraction and the guarded outer experiment on one
certified circuit. The outer verifier is unchanged. The honest sender
withholds the proof if the three multiproofs reveal positions that fail
the rank check. The check uses no witness or additional oracle calls.

<!-- outer-guarded -->

**What the observer sees.** Fix the inner tape and bridge scalars with
a nonzero response challenge. The observer gets the inner ciphertext,
the responses, the public trial identifier and either the statement
and proof or a refusal. It may make up to 2⁶³ adaptive calls after either
outcome. Prover and observer share one initially empty typed oracle,
including compression.

**What the simulator does.** Draw the inner message uniformly, solve the
public linear equation and run the same masked sender with the same release
check. The difference in positive observation probabilities is at most
7560 / 2¹²⁸, below 2⁻¹¹⁵. Neither side conditions on success.

**Honest acceptance.** With a covering placement and satisfying witness,
failure costs at most 255 / 2¹²⁸ + n / 2²⁵⁶ + `positionLoss` for a prior
history of length n. The claim may depend on the stamp and entry values.
Mask weights and the multiplier are uniform. The probability that uniform
distinct samples fail the rank check remains unbounded beyond the trivial
bound. A numerical guarantee of availability still needs this estimate.

**Extraction.** The full Recovery verifier uses the shared typed oracle.
The standalone outer theorem below also allows arbitrary commitments
and claims. It extracts a table satisfying the claim and agreeing with
the first commitment at more than the cutoff number of positions.

<!-- outer-knowledge -->

**Scope.** The simulation supplies the inner tape and bridge challenges
externally. It does not yet cover calls before the commitment, the bridge
nonce search or full Recovery verification. The native certificate checker
and its file reads remain trusted. Run `./check security` for the exact
statements and their transitive definitions. The [Recovery reader](../review/Knowledge.md)
explains counting and the separate parameter check.

<!-- Contents -->
