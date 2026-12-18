# RSM3 · Outer proof security review

Start with the statements below, printed by Lean. Follow the definitions
in **Knowledge**, **Prover** and **Simulation**, then use the other chapters for the calls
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

**Simulation with ideal field challenges.** Fix a public query pattern
and an affine bridge equation that holds for every masking of the word.
The [field view](../../verification/Privacy/RSView.lean) includes the anchors,
fold messages, sampled leaves and the entire terminal column.
[PublicTape.firstClaim](../../verification/Privacy/RSEndToEnd.lean) proves
how the verifier combines the bridge and mask equations for its first fold.

The observer sees the field view and every digest in all three cached
trees. It can then make adaptive calls to the same block compression
oracle used to build them. Both experiments start with an empty log
and use the same public release tests. With at most 2⁶³ observer calls,
the distinguishing advantage is below 2⁻¹²⁸.

The simulator masks a public solution, hashes the opened leaves and
samples independent digests for the hidden ones. It computes all parent
hashes normally.

The [proof](../../verification/Review/Commitment/Hiding.lean) swaps only the answers
at the final compression keys of hidden leaves. On a safe history, a
query at such a key determines the whole leaf and hence three hidden
field elements. For q observer calls, the bound charges

- (q + 2²³) / 2³⁸⁴ for guessing those elements,
- 2n(n + 1) / 2²⁵⁶ for an unsafe compression history, with n = q + 2²⁴,
- 13 · 2¹⁹ / 2²⁵⁶ for released field challenges that fail the privacy conditions.

The history bound includes a proof-only scan of hidden prefixes after
the observer has stopped. The simulator never needs those prefixes.

<!-- outer-privacy -->

**Acceptance on release.** The [standalone sender](../../verification/Review/Outer/Prove.lean)
commits the masked table on the verifier’s raw compression oracle. It runs
four folds, splits the resulting column, commits again and links the two
tables. After four more folds it repeats the transition. The last five
folds leave 128 coordinates. The sender transmits 96 and the verifier
recovers the remaining 32 from the evaluation constraints.

For a true linear claim, every released proof replays successfully on
the public verifier. This holds even if earlier calls reused keys. The
sender refuses on exhaustion, a zero opening coefficient or a singular
terminal system.

<!-- outer-replay -->

**Commitment agreement.** At the input tables specified by the public
plan, the three real trees in the privacy theorem are exactly the
sender’s commitment programs, including every unopened position.
The two splits use exactly the folded columns from the previous stage.

<!-- outer-commitments -->

**One successful attempt.** Fix a compression table, the public field
plan and the answers from the work searches. Assume the entry equation
is the mixed claim from `PublicTape.firstClaim`. For successful searches,
nonzero opening coefficients and a regular terminal system,
[Fields.agreement](../../verification/Review/Challenges/FieldTrace.lean) reconstructs
a path through the actual outer sender. The field view and cached trees
suffice to produce the proof and the structured calls, including every
failed nonce before each winner. The three private hashing traces come
from the same table and occur in protocol order.

This result checks each such path individually. It does not assign
probabilities to paths. The appendix isolates the additional definitions
used by this intermediate theorem.

**Independent challenges.** Sample a public 256-bit trial identifier
uniformly and use it as the state in all three typed stamps. Commitments
have separate roots. For the full sender, replacing every structured query
by an independent draw changes any observation in [0,1] by at most the
prior log length divided by 2²⁵⁶. The observation can use the identifier,
the proof or refusal and the entire final log, including failed nonce
trials. Both experiments reuse raw compression answers.

<!-- outer-prover -->

**Work searches.** For any one search in the independent experiment,
[SearchTape.factor](../../verification/Review/Challenges/SearchDraw.lean) lets us
sample a uniform winning answer before the search begins. Draw each
tag in order. A miss gets its own fresh answer. A hit uses the
preselected answer. Exhaustion discards it. This preserves the joint
distribution of the result and the entire log, including on refusal.

**Point draws.** [PointDraw.assemble](../../verification/Review/Challenges/PointDraw.lean)
is a bijection. The 1,041 field coordinates used for entry points and
fresh probes match the three stages exactly. The other tape entries
supply the 2,696 public mask weights and the multiplier.

**A full folding stage.** [Fields.stage](../../verification/Review/Challenges/FoldDraw.lean)
draws every probe, fold scalar and closing weight in advance. The remaining
work searches produce the same joint probability of release and any
observation of the result and ordered log. This assumes the plan uses
those draws and starts with the sender’s table, pins and mixed equation.
At the last fold there are no closing weights. The next link supplies them.

[Fields.firstDraws](../../verification/Review/Challenges/FirstDraw.lean) includes entry
and allows the bridge equation to depend on its public evaluations.
[Fields.nextDraws and terminalDraws](../../verification/Review/Challenges/LinkDraw.lean)
separate the link and terminal searches from their field draws and
retain the sender’s release checks. The weights can be sampled on a
fixed set of indices even though the sender indexes them by its exit state.
[Fields.leftLink and rightLink](../../verification/Review/Challenges/Visit.lean) identify
the actual carried equation and next table at both links. These identities
hold for every work tape, before checking which searches succeeded.
[Fields.stable](../../verification/Review/Challenges/Stability.lean) preserves the
earlier result and log when two plans agree on the input equation, table,
pins and local draws.

**Honest completeness.** Run the sender and public verifier on the same
typed oracle. The equation may depend on the stamp and entry evaluations.
It must be linear and true for every honest entry. A single attempt fails
if the sender refuses or the verifier rejects. From an empty log this has
probability at most 255 / 2¹²⁸, below 2⁻¹²⁰.

| Cause | Bound in units of 2⁻¹²⁸ |
| --- | ---: |
| Exhausting one of 13 fold, three position or two weight searches | 18 |
| Drawing 1 in a fold, making the opening coefficient zero | 13 |
| Singular final system of 32 equations | 224 |

Each search has at least 128 blocks of trials, each as long as the tag
space. Each block fails with probability at most one half. For the
[final system](../../verification/Review/Outer/TerminalRank.lean), start with the
32 coordinate readings and replace them one at a time by the 27 projected
anchors and five fresh probes. Each replacement can lose rank only if
a nonzero multilinear polynomial in seven variables vanishes. Earlier
queries cost the challenge replacement term once for the entire attempt.

<!-- outer-complete -->

**Adaptive observation.** The observer can query the shared oracle, retain
state, see the public trial identifier and the result, then query again.
It sees the statement and proof on release and learns of a refusal even
when no proof appears. Its inputs exclude the private log and the sender’s
random mask. In the comparison experiment only the sender’s structured
queries use independent draws. Count a positive observation only on release,
without conditioning on release. The difference costs at most 255 / 2¹²⁸
plus the maximum number of prior calls divided by 2²⁵⁶.

<!-- outer-observer -->

**One field tape for the entire attempt.**
[Fields.publicLaw](../../verification/Review/Challenges/PublicLaw.lean) preserves
the joint probability of releasing a proof and the observer answering
yes. Start with any prior history. Use uniform mask coefficients and
multiplier, and independent replies to the sender’s structured queries.
Draw the positions, link weights and closing scalars first. The remaining
points, mask coefficients and multiplier form exactly the uniform tape
of the privacy experiment.

The [field game](../../verification/Review/Challenges/FieldGame.lean) builds the three
real trees on the shared compression oracle. Its first tree and entry
points are independent of the equation, so the bridge can choose the
equation after seeing the stamp and evaluations. The zero equation used
to read those two projections drops out by
[Fields.beforeClaim](../../verification/Review/Challenges/CacheDraw.lean).

[Fields.publicWork](../../verification/Review/Challenges/PublicWork.lean) takes the
resulting view and caches. It draws the work and auxiliary tapes,
checks the actual release conditions, and reconstructs the proof and
structured calls. [Fields.resumeLog](../../verification/Review/Challenges/FieldGame.lean)
combines those answers with the compression history from the three trees.
The observer continues on that typed oracle. The proof uses a
[split execution](../../verification/Review/Challenges/Post.lean) to bound compression
calls. Lean proves both executions have the same output distribution.

[Fields.recoveryFieldBound](../../verification/Review/Challenges/PublicLaw.lean)
applies this equality to the verifier’s compiled equation. The adaptive
comparison still costs at most 255 / 2¹²⁸ plus the maximum number of
prior calls divided by 2²⁵⁶. The caller supplies the inner response
and mixing scalars as a function of the stamp and entry evaluations.

**Simulation of the typed outer attempt.**
[Fields.attemptPrivacy](../../verification/Review/Challenges/AttemptPrivacy.lean)
starts with an empty history and a fixed inner response and mixing scalars.
The public equation must hold for every masking of the word.
The observer gets the trial identifier, learns whether the prover refused
and can issue adaptive queries. On a release it gets the statement and
proof and can make up to 2⁶³ calls. Refusals contribute zero to the
simulated probability. The comparison pays for every real refusal.

The simulator starts with a public solution and a fresh mask. It
[builds the caches](../../verification/Review/Challenges/RandomObserver.lean) with
independent hidden digests and uses the same public work and observation
procedure as the field game. Fixing the work tapes and private observer
coins leaves a bounded compression algorithm for every possible history.
The observer can still adapt its next call to each answer.

The bound is 256 / 2¹²⁸ plus [the public test loss](../../verification/Review/Challenges/TestLoss.lean).
Lean [bounds that loss](../../verification/Review/Rank/RoundLoss.lean) by
1634 / 2¹²⁸ + `positionLoss`. The first term covers 120 fold and
projection checks and [1514 field guesses](../../verification/Review/Rank/PointLoss.lean)
for the multiplier, evaluation points and terminal reconstruction. The
union bound allows the checks to share draws. For uniformly sampled
distinct positions, [the rank bound](../../verification/Review/Rank/PositionLoss.lean)
is 38,844 / 2²⁰ + (1 − 38,844 / 2²⁰) × 15,004 / 2¹⁸.

**Certified Recovery.** The [checked loader](../../verification/Review/Load.lean)
pairs extraction with [honest Recovery acceptance](Recovery.md)
for a covering placement and a satisfying witness. This includes the
inner and bridge searches. The full failure bound without the rank guard
is 289 / 2¹²⁸ + n / 2²⁵⁶ for n prior queries.
[Honest acceptance](../../verification/Review/Challenges/JointComplete.lean) holds for
every choice of private pads and mask. The inner tape and bridge draws
can depend on the stamp and entry evaluations. From a history of length
n, the outer prover refuses or its verifier rejects with probability
at most 255 / 2¹²⁸ + n / 2²⁵⁶.

[Joint simulation](../../verification/Review/Challenges/JointPrivacy.lean) fixes the
inner tape and bridge scalars u, a and d with u nonzero. The observer
also sees the ciphertext and the two response values. The simulator
draws these uniformly and runs the outer simulator on the resulting
equation. Charging rank failure to privacy gives a loose bound of
1890 / 2¹²⁸ + `positionLoss`, at most 9.216%.

**Public rank check.** The [guarded sender](../../verification/Review/Rank/GuardedJoint.lean)
refuses when the indices in its three openings fail the rank test.
Its simulator runs the same sender on a public solution. With sender
inputs fixed, both experiments allow [adaptive queries](../../verification/Review/Rank/PriorPrivacy.lean)
before commitment and after release or refusal, up to 2⁶³ calls in total. Subtract
the observer's score when it always receives a refusal. The [difference](../../verification/Review/Rank/Centered.lean)
vanishes on bad positions. The [hidden query lemma](../../verification/Review/Outer/HiddenQueries.lean)
shows that this baseline is identical for both senders. Applying the
comparison for each sender and each observation costs 4 × 1890 / 2¹²⁸.
The acceptance bound adds `positionLoss` with uniform weights and multiplier.
See [the focused contract](Guarded.md).

**Full Recovery.** The [guarded attempt](Recovery.md)
samples both searches, retains unsuccessful trials and binds them to
the simulated commitment and entry evaluations. Its simulation bound
is 3561 / 2¹²⁸ including refusals. The observer can use prior answers
to select valid sender inputs and keep its state across the attempt.

<!-- Contents -->
