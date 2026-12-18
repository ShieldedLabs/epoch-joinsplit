# Outer proof security review

Start with the two statements below, printed by Lean. Follow the definitions
in **Knowledge** and **Privacy**, then use the other chapters for the calls
they make. Shared source lines appear once. Run `./check security` to rebuild
this guide and the [Recovery reader](knowledge.md).

**Extraction.** The prover can choose a commitment, equation and proof after
adaptive queries. Verification continues on the same typed random oracle.
One fixed circuit gets seven public verifier outputs and access to a reverse
index of the compression log. It has 2⁵⁴ abstract cost units. Its table must
satisfy the equation and match the first commitment at more than the cutoff
number of positions, using the partial word frozen at first exposure. The
probability of acceptance with an invalid table is at most
q / 2¹²⁸ + 4q(q + 1) / 2²⁵⁶ for q total prover and verifier calls.

<!-- outer-knowledge -->

**Simulation.** Supply the affine equation `c.claim` to the verifier above.
The hypothesis below requires every masked table to satisfy that equation.
The simulator solves the equation using only public coefficients. Compare
one attempt, including refusal. With a + b ≤ 2¹²⁸ indexed leaf queries,
the distinguishing advantage is below 2⁻²³³.

<!-- outer-privacy -->

**Where the experiments differ.** Privacy fixes the positions, fold challenges
and mixing scalars. It averages over independent out-of-domain points, mask
weights and the multiplier. An oracle query hashes a whole leaf and a public
function combines child digests. Extraction permits queries to individual
compression blocks. Both results use the same field and equation language.
They leave Fiat–Shamir simulation and honest acceptance open.

<!-- Contents -->
