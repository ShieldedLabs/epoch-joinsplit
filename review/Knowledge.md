# Recovery JoinSplit security review

**Knowledge model**  The prover and verifier share a typed random oracle. A fresh key draws
uniformly from its answer type. A repeated key reuses the answer. The 200 public
bytes are part of the transcript keys. Merkle compression has its own domain.

**Extraction**  Fix the checked Recovery key and any layout. One extractor works for
every adaptive prover. If acceptance has probability p, then acceptance **and**
recovery of a valid transfer for the submitted bytes has probability at least
p − ε. Here q bounds the combined number of prover and verifier queries,
and ε = q / 2¹²⁸ + 4q(q + 1) / 2²⁵⁶. For p > 0 the conditional
failure probability given acceptance is at most ε / p.

**Honest acceptance**  [The Recovery reader](../review/Recovery.md) and
`target/recovery.md` combine extraction, honest acceptance and two
simulation claims on the same typed oracle. For a satisfying witness and
covering placement, the bound on refusal or rejection is 289 / 2¹²⁸ +
n / 2²⁵⁶ for n prior calls.
This includes the inner and bridge searches and excludes the rank guard.

**Typed Recovery simulation**  With an empty prior history, the full
unguarded attempt has a public release simulator. Its 9.216% bound
charges position rank failure and all real refusals. The observer may
make up to 2⁶³ adaptive calls on release. The separate search simulation
is exact for a fixed stamp, entry pin, mask and arbitrary prior history.

**Ideal privacy**  For a checked covering placement and satisfying assignment,
one attempt with ideal challenges and an indexed leaf oracle has a public
simulator. Its distinguishing advantage includes refusal and is less than
2⁻²³³ for at most 2¹²⁸ leaf queries. The simulator uses a different experiment
from the shared typed oracle above.

**Typed outer prover**  Start with [the guarded contract](../review/Guarded.md)
and the generated `target/guarded.md`. `Review.loadGuarded` combines full
extraction with honest outer acceptance and witness-free outer simulation.
The observer may query before and after commitment. The sender inputs,
inner tape and bridge challenges are fixed before the observer starts.
The public rank check charges rank failure to honest availability. With
uniform mask weights and multiplier and an empty prior log, the failure
bound is 9.216%. `Review.loadWithOuter` also gives the original
sender's comparison, which charges that loss to privacy. See the
[outer reader](Outer.md) and `target/outer-joint.md` for the additional
definitions.

Run `./check security` to build the expanded reader in `target/knowledge.md`.
Run `./check review` after preparation to check the artifacts too.
With Python packages `markdown-it-py` and `Pygments` (Lean 4 support)
installed, the same command also builds `target/knowledge.html`.
Start with `KnowledgeSound` and its instance `Knowledge`. Then read
`Secure` and `check` to see which verifier the guarantee covers. Follow
the calls in the Verifier chapter. In the HTML reader, dotted underlines
link selected calls to their definitions. Expand **Lean signatures** for
implicit parameters and the full type of each definition. The **Show comments**
control switches between annotated and compact views.

For extraction, follow Knowledge through Encoding. Check
which requests share an answer and which equations must pass. Continue
through Interface to see the concrete parameters, Merkle checks, shared
definitions and bit conversions. In Computation, check what the extractor
can see and how much each operation costs. Revisit shared definitions
whenever they change. For privacy, start with Privacy and Messages.
The [outer reader](Outer.md) and the outer counts trace [extraction](../verification/Review/Outer.lean)
and [simulation](../verification/Review/RawPrivacy.lean) independently. Their
statements include different internals from the combined Recovery reader.
The counts overlap and should not be added together.

For outer extraction, the prover chooses an equation and first commitment.
The same seven verifier outputs feed both decoders. The outer decoder gets
no statement bytes. It must recover a table that satisfies the equation
and agrees at more than the cutoff number of positions with the partial
word frozen when the first root was exposed. The log enters this relation
to specify that word. At the Recovery boundary, validity depends only on
the statement and transfer. The stronger [internal transcript result](../verification/Ironwood/Online/Knowledge.lean)
also rules out a failing accepted transcript selected after seeing the log.

<!-- Contents -->

## Guarantees

The [loader](../verification/Review/Load.lean) has type
`IO { i : Review.Instance // Review.Guarantees i }`. Its native input check constructs
the circuit, checks its certificate and dimensions, and compares the kernel
with `circuits/recovery.iwk`. Lean proves the result for the returned
matrices. The IO check can fail and its file reads and native execution are
trusted. The hash printed by the command identifies the file you checked.

The same circuit determines the verifier key and the sender's binary
equations. The certificate is used in the proof of `bundle`. It is independent
of the statement and does not have to be supplied by the reader.

<!-- Guarantees -->

## Knowledge

The adversary is any terminating query tree returning bytes and a proof.
Fixing its private coins gives such a tree. The verifier continues on the
same log. Rejection is `none`. On success, `some` contains public roots,
fold paths and the terminal column. The extractor also gets the statement
bits and the completed compression log. It cannot submit queries or rewind
the prover. The maximum q includes both parties, repeated requests and
even branches with inconsistent answers to repeated requests.

Read `∃ extract … ∀ prover` from left to right. The extractor is fixed
before the prover picks a statement, even if that choice depends on
earlier answers. The same extractor must work in every case.

| Symbol in `KnowledgeSound` | Meaning here |
| --- | --- |
| `Q`, `O q` | An oracle key type and the type of answers to key `q` |
| `x : X`, `p : P` | The submitted 200 bytes and the prover’s messages |
| `z : Z` | What verification returns on success |
| `observe x z log : V` | What the extractor can see after that success |
| `allowed extract` | A circuit computing the extractor fits the budget |
| `valid x w` | The witness bits `w : W` decode to a transfer opening `x` |

In the Lean below, `p` inside `(x,p)` is the proof. `run.prob` measures
the event described by `failure`.

<!-- Knowledge -->

## Verifier

Start at `check`. Read `let x ← step` as “run the step and name its
answer x”. If it rejects, stop. A plain `:=` defines a value.
`atKey` selects which transcript context goes into each oracle key.
A pair’s first and second components are written `.1` and `.2`.

1. `check` asks for the first out-of-domain points. Their claimed values
   enter the inner key and the first folding state together.
2. `inner` draws the packet and skip challenges. Follow `rounds` for 21
   sumcheck steps, then a mix and `switches` for seven Frobenius steps.
   At the transition, `transpose` computes the coefficients of the bit
   equation and `start` rewrites it as 128 equations on packed words.
3. `bridge` draws the weights. `equation` evaluates a single constraint
   on a candidate table. `affine` turns it into the first folding claim.
4. `verifyStages` runs four folds, a link, four folds, a link and five
   folds. Each `link` authenticates the previous openings before asking
   for mixing weights. `close` checks the last column and its openings.

<!-- Verifier -->

## Requests

A request consists of a branch context and a local key. `family` gives
the key and answer types together. A vector of challenges can be one
answer and costs one call. `outside` adds keys from another family.
The prover may issue requests the verifier never makes, including the
generic packet request labeled `unused`.

For inner requests, `Question.shape` lists the answer type, work bits
and number of excluded outcomes. A masked key gives a public question
and an interpretation at every possible pad. The adversary may use any
bijection of those answer spaces. The verifier uses equality casts.

<!-- Requests -->

## Trials

Within a given inner context, two verifier requests reuse a draw exactly
when the labels agree and the questions agree at every pad. All pads see
the same draw. The zero pad determines the public interpretation.
`draw` checks the nonce, queries once and rejects a nonzero work tag or
an excluded outcome. This specifies an ideal oracle. No enumeration of
pads is proposed for an implementation.

<!-- Trials -->

## Bridge

The inner check ends with a question about hidden words. The folds
need one equation on a table. The bridge reads the words and pads from
the same hypothetical table `t` and combines their checks into `e(t) = 0`.

Why can the verifier do that without knowing `t`? The square and product
terms cancel when expanded. In the resulting affine expression,
`e(0)` is the constant. To find one coefficient, set just that entry to
one and subtract `e(0)`. That is exactly what `affine` does.

<!-- Bridge -->

## Weights

The bridge assigns 2,696 random coefficients in increasing address order.
All other coefficients are zero. Read `counts` in forward fold order.
For an odd address `2j + 1`, reserve it if `j` is below this fold’s count.
For an even address `2j`, continue at the next fold with address `j`.
After 13 folds, reserve all 128 remaining positions.

The three stages contribute 979, 975 and 614 odd positions. Together with
the 128 terminal positions these account for the full draw. This placement
is part of the verifier. The [sender’s privacy checks](../verification/AuditPrivacy.lean)
are separate and impose no condition on the adaptive prover in this claim.

<!-- Weights -->

## Folds

A fold replaces a pair of values `u, v` by `u + r · (v − u)`.
The verifier tracks equations about the smaller table. It draws probe
points, then binds the reported endpoints before choosing `r`. Track the ordinary equation, the anchored values
and the fresh evaluations separately. The last stage takes 96 coordinates
from the proof. In `solve`, the fold count must be five and exactly one
choice of the remaining 32 coordinates must satisfy every anchor and
fresh evaluation. Then `close` checks the completed column and openings.
Lean [proves](../verification/Boundary/Equations.lean) that this rule
and the reconstruction algorithm agree even when they reject.

<!-- Folds -->

## Encoding

`encode` evaluates a Reed–Solomon symbol. For each set bit j of a
coefficient index, multiply by the polynomial vanishing on the first
2ʲ domain points, normalized to one at point 2ʲ. `unsplit` puts the
coordinate bits back together. `carry` keeps the ordinary equation
with weight one and mixes in the anchored values, fresh evaluations
and authenticated symbols.

<!-- Encoding -->

## Privacy

Compare `PublicTape.real` and `PublicTape.simulate`. Only the first receives
the witness. The simulator samples the public inner messages uniformly,
solves the resulting public claim and uses fresh masks. Both sides perform
the same public release test. The observer sees the field draws and may
make further leaf queries. The bound applies before conditioning on release.

<!-- Privacy -->

## Messages

Read `Plan.view` to see every disclosed field. It includes the entire
terminal column and all opened symbols, even those the verifier reconstructs.
Positions, folds and mixing weights may be fixed. The out-of-domain points,
mask weights and multiplier are independent uniform draws.

<!-- Messages -->

## Release

Follow `Sender.Pass` to the two position checks and the nondegeneracy
conditions. A failed check withholds the proof. The bound includes the
possibility of an undetected exceptional field draw.

<!-- Release -->

## Trees

Compare `Tree.commit` and `Tree.simulate`. The simulator queries opened leaves
and samples the other digests. Both use the same public parent function.

<!-- Trees -->

## Placement

A checked placement separates the live witness pairs, pads, helpers and
masks. Coverage rules out omitting any pair the circuit reads.

<!-- Placement -->

## Sender

The inner sender masks each field message. The bridge mixes its terminal
equation with the helper and response equations before the outer folds.

<!-- Sender -->

## Circuit

The key and sender refer to the same binary constraints. The public
input is the leading one and the 200 bytes in little-endian order.

<!-- Circuit -->

## Codes

These are the encoders used to construct the privacy view. Compare the
evaluation points and lane order with Encoding.

<!-- Codes -->

## Schedule

The verifier runs all three stages in order. Each fold combines pairs
of lanes until one remains. Split that lane for the next stage.
For example, the 4,096 survivors of the second stage fill 32 lanes
of 128. The five final folds leave the 128 values checked by `solve`.

| Stage | Lanes | Coordinates per lane | Folds | Encoded positions | Positions sampled |
| --- | ---: | ---: | ---: | ---: | ---: |
| First | 16 | 65,536 | 4 | 2²⁰ | 56 |
| Second | 16 | 4,096 | 4 | 2¹⁸ | 38 |
| Third | 32 | 128 | 5 | 2¹⁷ | 11 |

The fixed packet prefix and byte grid below determine the inner challenges.
The grid uses powers of `byteGenerator` directly in the challenge field.
The leaf format uses little-endian lane indices and four elements per block.

<!-- Schedule -->

## Merkle

Each transmitted leaf omits its zero lane. Solve for that lane from the
folded value, require a nonzero coefficient, hash the tree and match each
requested position to its own leaf index. A hidden subtree contributes
only its digest. Follow `authenticate` → `root` → `leaf` for the order
and inputs of the hash calls. A reverse lookup in the extractor’s log
returns the last matching tree entry.

<!-- Merkle -->

## Computation

One fixed straight-line circuit has cost at most 2⁵⁴ after verification,
given an indexed compression log. Only the lookup gate can inspect it.
A wire describes its value on **all**
inputs at once. Static indexing, wiring and fan-out are free. Both inputs
of a switch must already have been computed. Read the constructors below
as the complete instruction set. Polynomials are arrays of coefficients.
The circuit pays for scalar operations, including division steps.
A multiply-add or a field inverse costs one unit. Comparing k-bit
words costs k units.
This is a conservative nonuniform arithmetic model. It does not bound wall
time, memory, verifier replay, or the cost of a uniform circuit generator.

Indexing takes a scan of the compression log and 256 trie edges per retained
entry. The [index proofs](../verification/Boundary/Index.lean) check the edge
count and agreement with the lookup rule. A lookup is charged 256. The
fixed output parsing in Interface is a representation convention, outside
the circuit budget.

<!-- Computation -->

## Probability

Drift defines the probability space by recursion on the query tree.
`Check` stops on rejection. `scope` adds a context to every local request.
The log records first answers in chronological order.

<!-- Probability -->

## Tables

`Fin n` means an index from zero through n − 1. `Bits n` is an n-bit
address, so it has 2ⁿ possibilities. `Table F m b` takes a b-bit lane
and an m-bit coordinate and returns a field element. Each challenge
in a `Path` removes one lane bit. After all b steps only one lane remains.

<!-- Tables -->

## Drift

These are the verifier definitions from the pinned Drift protocols.
At each step, look for the quantity passed to the next step.

| Step | What to follow |
| --- | --- |
| `LaneSkip.proposed` | Interpolate through zero at the 64 lanes and the 63 supplied values elsewhere. Evaluating at the skip challenge gives the starting target. |
| `Sumcheck.advance` | The two numbers in `m` give the linear and quadratic coefficients. The old target fixes the constant. Evaluate at `r` and multiply by the equality weight `e`. |
| `R1CS.rhs` | Mix the final two gate values with the sumcheck target. The copy constraint adds zero on this side. |
| `Frobenius.advance` | Combine the two halves of the coefficient array `q` and update the targets `c` with the same challenge. |
| `Folding.advance` | `ordinary` carries the running equation. Update each anchor from its slope and each fresh evaluation from its two endpoints. |

The reduction, extraction and probability proofs are internal.

<!-- Drift -->

## Field

The challenge field is a quadratic extension of the 64-bit field.
Coordinates use the power bases. The inner reduction also uses the
trace-dual basis. Check the byte embedding against the intended field.

<!-- Field -->

## Interface

The extractor outputs 21,556 bits. `unpack` fixes their interpretation,
including byte order and the identity point. `Opens` requires the public
encoding to equal the exact statement. These conversions count toward
the review even when reviewing the transfer rules separately.

<!-- Interface -->

## Transfer

Read `transferRules` together with `Sequential.defined`. Zero value waives
membership only. Anchor recognition, nullifier freshness and other
consensus checks remain external.

<!-- Transfer -->

## Hashes

These are the hash functions in the transaction specification.
The verifier's typed oracle is independent of them.

<!-- Hashes -->

## Audit boundary

The [audit](../verification/AuditReview.lean) follows the compiled type of
`Review.load` into the definitions it uses. Lean checks the proofs, including
[equality of the query trees](../verification/Review/Proof/Verifier.lean)
and the [costed extraction theorem](../verification/Review/Proof/Sound.lean).
See `target/knowledge-audit.txt` for the postcondition and the axiom list.
Only propositional extensionality, classical choice and quotient soundness
are allowed as axioms.

The [reader generator](../tools/knowledge.py) assigns declarations to
chapters. It fails on unclassified modules, missing source ranges outside
known generated helpers, or counts reaching 500 through Encoding or
900 outside the specification for knowledge alone. It also checks the
two outer results together and the combined Recovery interface. Only
the Orchard parameter arrays are counted separately in the latter.

Counts cover distinct nonblank source lines in reachable declarations,
excluding comment-only lines. Indented line comments inside the Lean
definitions appear alongside the code. The native loader and the audit tools are
outside this measure of the mathematical statement. The excerpts omit
surrounding imports and section binders. Namespace labels and links to Lean's inferred types
supply context. The source links lead to the original definitions.
Theorem bodies, implementation details of subsingleton finite enumerations
and equality decisions, and Lean's standard and Mathlib dependencies are
outside the count. Compiler-generated helpers without separate source
positions still contribute their dependencies. The reader is a navigation
aid. Lean checks the original sources. The rendered excerpts cannot
be compiled on their own.

The [Orchard arrays](../lean/Spec/Recovery/Orchard.lean) are data.
The [parameter check](../review/Parameters.lean) compares 1,030 points and 201 field
elements to the generated parameter file. Review the provenance of that
file separately. The comparison alone does not authenticate its origin.
