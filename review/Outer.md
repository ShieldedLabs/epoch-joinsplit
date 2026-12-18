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

**Acceptance on release.** The [standalone sender](../verification/Review/Prove.lean)
commits the masked table on the verifier’s raw compression oracle. It runs
four folds, splits the resulting column, commits again and links the two
tables. After four more folds it repeats the transition. The last five
folds leave 128 coordinates. The sender transmits 96 and the verifier
recovers the remaining 32 from the evaluation constraints.

For a true linear claim, every released proof replays successfully on
the public verifier. This holds even if earlier calls reused keys. The
sender refuses on exhaustion, a zero opening coefficient or a singular
terminal system. The theorem does not bound the overall refusal rate.

<!-- outer-replay -->

**Independent challenges.** Sample a public 256-bit trial identifier
uniformly and use it as the state in all three typed stamps. Commitments
have separate roots. For the full sender, replacing every structured query
by an independent draw changes any observation in [0,1] by at most the
prior log length divided by 2²⁵⁶. The observation can use the identifier,
the proof or refusal and the entire final log, including failed nonce
trials. Both experiments reuse raw compression answers.

<!-- outer-prover -->

**Remaining gap.** These two theorems run the same standalone sender.
They compare two ways of answering its queries, without replacing the
witness. The privacy theorem above uses a different experiment with
indexed whole-leaf hashing, a public parent function and public release
tests. A Fiat–Shamir simulation still needs to handle observable
compression queries, relate the field disclosures and account for
refusals. Recovery also inserts the inner proof and bridge after entry.

<!-- Contents -->
