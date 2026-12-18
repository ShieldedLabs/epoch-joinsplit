# Outer proof security review

Start with the statements below, printed by Lean. Follow the definitions
in **Knowledge** and **Privacy**, then use the other chapters for the calls
they make. Shared source lines appear once. Run `./check security` to rebuild
this guide and the [Recovery reader](Knowledge.md).

**Extraction.** The prover can choose a commitment, equation and proof after
adaptive queries. Verification continues on the same typed random oracle.
One fixed circuit gets seven public verifier outputs and access to a reverse
index of the compression log. It has 2⁵⁴ abstract cost units. Its table must
satisfy the equation and match the first commitment at more than the cutoff
number of positions, using the partial word frozen at first exposure. The
probability of acceptance with an invalid table is at most
q / 2¹²⁸ + 4q(q + 1) / 2²⁵⁶ for q total prover and verifier calls.

<!-- outer-knowledge -->

**Simulation.** The hypothesis below requires every masked table to
satisfy the public affine equation `c.claim`. In Recovery this is the
bridge equation before batching. The verifier adds the mask equation
scaled by the public multiplier. [PublicTape.firstClaim](../verification/Privacy/RSEndToEnd.lean)
proves that the first fold uses precisely those combined coefficients and
that the target is the bridge target plus the multiplier times the mask sum.
The simulator solves the equation using only public coefficients. Compare
one attempt, including refusal. With a + b ≤ 2¹²⁸ indexed leaf queries,
the distinguishing advantage is below 2⁻²³³.

<!-- outer-privacy -->

**Honest openings.** [The sender](../verification/Review/Commit.lean)
hashes the RS leaves on the shared compression oracle before learning the
sample. It prunes the tree to the requested positions and omits lane zero.
For every sample, authentication of the honest folded values succeeds
exactly when the coefficient of that lane is nonzero. This covers all three
stage sizes. It does not establish that the remaining verifier checks pass.

**Where the experiments differ.** Privacy fixes the positions, fold challenges
and mixing scalars. It averages over independent out-of-domain points, mask
weights and the multiplier. An oracle query hashes a whole leaf and a public
function combines child digests. Extraction permits queries to individual
compression blocks. Both results use the same field and equation language.
They leave Fiat–Shamir simulation and honest acceptance open.

**Challenge freshness.** The separate result below applies to an adaptive
algorithm whose structured query prefixes can each arise from the verifier
on some proof. The proof may depend on earlier answers. Compression queries
may be interleaved freely. If the first stamp is fresh, replacing structured
challenges with independent draws and recording them on the shared log
preserves every continuation, including one that reruns the verifier.

For a uniform 256-bit value mapped injectively to first stamps after fixing
the prior log, the probability that the two expectations differ is at most
the log length divided by 2²⁵⁶.

<!-- outer-fresh -->

**Standalone first stage.** [The sender](../verification/Review/First.lean)
hashes the masked table, samples a public 256-bit trial identifier and
uses it as the typed stamp’s state. It queries entry points, computes their
values and runs four folds. Each fold tries up to 2¹⁹ distinct nonces
and refuses if none returns a zero tag. For fresh keys, [workLaw](../verification/Review/Folds.lean)
gives an exhaustion probability of (1 − 2⁻¹²)^(2¹⁹) per fold. The successful
scalar and mixing weights are uniform.

Replacing all these structured draws by independent ones changes any
continuation in [0,1] by at most the prior log length divided by 2²⁵⁶.
The continuation can see the cached tree, failed queries and private
column. [firstCorrect](../verification/Review/First.lean) proves that, for
a true linear claim, every release replays to the same exit in the public
verifier. These results cover the first stage of the outer argument alone.
Recovery inserts inner and bridge queries after entry. The two links,
terminal check and simulation of observable compression queries remain open.

<!-- outer-first -->

<!-- Contents -->
