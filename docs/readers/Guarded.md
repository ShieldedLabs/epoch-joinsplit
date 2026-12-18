# RSM3 · Recovery with a public rank check

Start with the [checked contract](../../verification/Review/Load.lean).
It puts Recovery extraction and the guarded outer experiment on one
certified circuit. The outer verifier is unchanged. The honest sender
withholds the proof if the three multiproofs reveal positions that fail
the rank check. The check uses no witness or additional oracle calls.

**What the check means.** At folds 4 and 8, can we change the low
coefficients in the unreserved lanes to obtain any prescribed readings
at the old positions while keeping the new openings fixed?
[The sender](../../verification/Privacy/Sender.lean) asks exactly this
[question](../../verification/Privacy/Positions.lean). Lean proves it is
[equivalent](../../verification/Review/Rank/Criterion.lean) to finding a
nonsingular maximal minor. The matrices are needed only to prove the
bound and to implement the check.

<!-- outer-guarded -->

**What the observer sees.** Fix the statement, witness, inner tape and
bridge scalars with a nonzero response challenge. The observer can query
the shared typed oracle before commitment and keep its state. It then
gets the inner ciphertext, responses, public trial identifier and either
the statement and proof or a refusal. It can query again after either
outcome. The two phases together may make up to 2⁶³ adaptive calls,
including compression.

**What the simulator does.** Draw the inner message uniformly, solve the
public linear equation and run the same masked sender with the same release
check. The difference in positive observation probabilities is at most
7560 / 2¹²⁸, below 2⁻¹¹⁵. Neither side conditions on success.
The [order of queries](../../verification/Review/Outer/HiddenQueries.lean) matters
only through the answers the algorithms use. With the sender inputs fixed,
Lean [moves the observer's first phase](../../verification/Review/Rank/PriorPrivacy.lean)
past the sender and proves equality for the entire continuation.

**Honest acceptance.** With a covering placement and satisfying witness,
the probability of refusal or rejection is at most 9.216% + n / 2²⁵⁶
for a prior history of length n. The claim may depend on the stamp and
entry values. Mask weights and the multiplier are uniform.

**Where 9.216% comes from.** Fix the new openings. At each inherited
reading, a correction that preserves earlier readings can fail to
change this one only at a root of its polynomial. Summing the
[degree bounds](../../verification/Review/Rank/Bound.lean) gives at most
a = 38,844 / 2²⁰ for the first matrix and b = 15,004 / 2¹⁸ for the
second. [Requiring distinct positions](../../verification/Review/Rank/SampleRank.lean)
can only help because a repeated reading cannot realize arbitrary targets.
The matrices share the middle sample. Fix the middle and last samples
first. If the second matrix passes, the first still fails with probability
at most a. Thus [joint failure](../../verification/Review/Rank/PositionLoss.lean)
costs at most a + (1 − a)b. Adding 255 / 2¹²⁸ and rounding up gives
9.216%. This conservative estimate uses a single choice of columns in
each matrix. It gives no evidence that refusals are common.

**Extraction.** The full Recovery verifier uses the shared typed oracle.
The standalone outer theorem below also allows arbitrary commitments
and claims. It extracts a table satisfying the claim and agreeing with
the first commitment at more than the cutoff number of positions.

<!-- outer-knowledge -->

**Scope.** This outer experiment fixes the inner tape and bridge
challenges externally. The [full guarded contract](Recovery.md)
runs both searches on the typed oracle. It gives a simulation bound of
3561 / 2¹²⁸ including refusals even when prior answers determine sender inputs.
The native certificate checker and file reads remain trusted. Run `./check security` for the exact
statements and their transitive definitions. The [Recovery reader](Knowledge.md)
explains counting and the separate parameter check.

<!-- Contents -->
