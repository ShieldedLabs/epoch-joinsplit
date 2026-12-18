# RSM4 verification

Lean proves [extraction](#recovery-extraction), [honest acceptance](#full-recovery-on-one-typed-log)
and [statistical zero knowledge](#statistical-zero-knowledge) for one Recovery
system in the typed random oracle model. Start with the
[loader](../../verification/Review/RSM4/Load.lean) to see the three statements
on the same checked circuit and key.

The earlier [RSM3 system](../../verification/Review/System.lean) checks
the rank of the sampled positions. Its 9.216% failure bound applies
only to that experiment.

Run `./check security` and open `target/rsm4.md` or the
[standalone reader](../../verification/README.md#rsm4). Read through
**Zero knowledge** for all three guarantees. Each chapter adds only the
definitions that earlier chapters have not covered. The appendix contains
the Orchard parameter arrays used by the transfer opening relation.

For the outer experiments, open `target/rsm4-components.md`. Its last
chapter covers the intermediate observation experiment for the full sender.
The guarded RSM3 contract remains in `target/system.md`.

## What changes

Keep the 2,696 masks, adjacent pairs, 13 folds, three reserved lanes
and original query counts. Before the first root, sample a uniform public
field element z independently of the masks and bind it in the transcript.
The prover adds 16 bytes. There is no new setup, rank test or retry.

For the first two RS encoders, add z times a designated higher odd
coefficient to each of the first 56 or 38 coefficients in every lane.
The sources are disjoint from the destinations. In characteristic two
the same operation undoes the change. Sumcheck still uses the original
word. The verifier applies the corresponding change to the weights
in the two links. See the [basis and dual](../../src/outer/shear.rs).

The [basis change](../../verification/Ironwood/Outer/Shear.lean) is a linear
equivalence. Its inverse subtracts the same correction. The [schedule](../../verification/Review/RSM4/Basis.lean)
enumerates unreserved lanes by increasing degree in the next stage.
[`primary_matches` and `secondary_matches`](../../verification/Review/RSM4/LinkShear.lean)
check that all 94 source indices agree with the interpolation proof.
Only the proof needs the interpolation machinery. The verifier and
extractor use the schedule directly.

The [prover](../../src/outer/protocol.rs) accepts low-bit pairs. Its
privacy checks compare field elements, as specified by
[Checks](../../verification/Review/RSM4/Privacy.lean). The prover knows the
terminal word and sends its last 96 values. Only the
[verifier](../../src/outer/terminal.rs) solves the 32 equations for the
omitted values. A singular system can therefore yield a published proof
that fails verification.

## What Lean checks

Fix the public coins. For each of the 13 folds a
[local change](../../verification/Privacy/Local.lean) varies the odd mask
of a pair by v and the even one by `-rv/(1-r)`. This preserves the fold
exit and every later input. The [backwards proof](../../verification/Privacy/Backwards.lean)
shows each fold can realize its local targets outside the exceptional
events. Equal outputs force equal terminal words, then equal targets
from the last fold to the first. Counting gives surjectivity onto the
chosen coordinates and 126 auxiliary coefficients.

[Image containment](../../verification/Privacy/Query.lean) follows for
the whole view. For each difference preserving the claim, match its
chosen coordinates with masks and replay the rest. Setting the view
to zero instead leaves three free field elements that move every
unopened leaf. The prover never runs this construction.

Folds five and nine also have to match the preceding stage's openings.
Fix any three lists of distinct positions and the fold and mixing coins.
After fixing a fold exit, the odd member of each mask pair determines
the even member. Vary those odd members while keeping new openings fixed.
The change in old readings is A + z B. By interpolation, B alone can
supply every requested old reading. Restrict to a right inverse of B.
The resulting square matrix has the form M + z I. Its determinant is
monic, so at most 56 or 38 values of z can fail at the respective links.
This argument covers consecutive positions too.

* [The RS code bounds](../../verification/Review/RSM4/ShearedCode.lean)
  hold for every scalar. At most 94 scalars can fail either link.
  Converting this count to a probability requires the honest uniform draw.
  Choosing a fixed scalar at setup needs a separate argument.
* [Outer knowledge](../../verification/Review/RSM4/Knowledge.lean) holds
  for any fixed rule mapping the first commitment stamp to z. The
  adversary may try many stamps before choosing one. The extractor gets
  z, the verifier exits and the compression history. Within the original
  2⁵⁴ gate budget it recovers a word satisfying the claim and agreeing
  with the frozen first commitment, subject to the same query bound.
  Knowledge requires no random choice assumption on z.
* [Simulation](../../verification/Review/RSM4/Privacy.lean) includes public
  refusal. For u prior and v subsequent leaf calls, the advantage is at
  most `(u+v)/2^384 + 13·2^19/2^256 + 94/2^128`. The last term pays
  for both links.
  The bound allows publication on exceptional draws.
* [Field loss](../../verification/Review/RSM4/Availability.lean) is at most
  `639/2^128` for every basis scalar and sample pattern, averaging over
  uniform field and fold draws. This contributes to completeness.
  It excludes nonce exhaustion and does not prove full verifier acceptance.

| Event | Completeness charge × 2¹²⁸ | Privacy charge × 2¹²⁸ |
|---|---:|---:|
| Zero mask multiplier | 1 | 0 |
| Checked OOD suffix coordinate equals one | 340 | 0 |
| Carried point collides with a fold challenge | 48 | 0 |
| Fold challenge equals zero or one | 26 | 0 |
| Singular terminal system | 224 | 0 |
| Exceptional link scalar | 0 | 94 |

An OOD point evaluates a mask prefix of length m. Its first
`ceil(log₂ m)` coordinates vary within the prefix. Each later coordinate
x contributes the same factor `1-x` to every term. Only those factors
need a nonzero check. Projection drops coordinates from the front, so
the [suffix proof](../../verification/Review/RSM4/Suffix.lean) checks each
point once, including points carried to the next stage. The stages
test the last 9, 5 and 2 coordinates of 18, 18 and 44 points respectively.
That is 340 comparisons across 1,041 uniform OOD draws.

The first four events give a [refusal bound](../../verification/Review/RSM4/Availability.lean)
of `415/2^128`. Both experiments return the same refusal on these
draws. Only [48 of the 248 probes](../../verification/Review/Rank/PointLoss.lean)
come from a preceding fold. The terminal charge covers all singular
draws, including any already counted among refusals.
The remaining leaf and local algebraic terms appear only in simulation.

### Why terminal rejection costs no privacy

The simulator has to match the image of valid differences. Some
transmitted values can be dependent. In the proof we [choose 2,247
coordinates](../../verification/Privacy/Wire.lean) that determine the
full field view. Keep all 128 terminal values, including the 32 that the
wire omits. In exchange, drop the 27 final-stage anchor answers and
the right endpoint of each of the five last fresh evaluations.

The [slopes](../../verification/Privacy/Endpoints.lean) recover the
anchors by following them backwards from the terminal word. For the
last five pairs, the terminal evaluation is `(1-r)L + rR`. We know L
and r is nonzero, so we can [recover R](../../verification/Privacy/Replay.lean).
These identities hold on every released tape, even when the 32 terminal
equations are singular. This change affects only the privacy proof.

Run `cd verification && lake --wfail build Review.RSM4.Audit Review.System` to
check both versions and the [axiom audit](../../verification/Review/RSM4/Audit.lean).
The [dense replay](rank.md#sampling-the-rust-sender) is a Rust test.

## Typed outer sender

The [sender](../../verification/Review/RSM4/Send.lean) uses the first
128 bits of a fresh 256-bit public trial identifier for the basis.
Both halves remain in every structured query. The
[freshness proof](../../verification/Review/RSM4/Fresh.lean) counts previously
queried identifiers, so the first root can depend on the basis. Replacing
the structured challenges with independent replies costs at most
`h/2^256` for a prior log of length h. This includes failed nonces and
refusals. Raw compression keeps its ordinary shared lookup rule.

For any true linear entry claim, [replay](../../verification/Review/RSM4/Replay.lean)
succeeds on the same log whenever the sender publishes and the terminal
system is regular. The exit retained for this lemma is private to the
analysis. The verifier receives the usual proof.

[Acceptance](../../verification/Review/RSM4/Acceptance.lean) for a supplied
true linear claim includes 18 nonce searches. Each costs at most one
field guess. The 414 outer field exclusions plus those searches give
`432/2^128 + h/2^256` for refusal. Adding the terminal charge gives
`656/2^128 + h/2^256` for refusal or rejection, with no conditioning
on publication.

The [Recovery specialization](../../verification/Review/RSM4/Recovery.lean)
starts from a satisfying circuit witness and a covering placement. It
uses the compiled bridge equation and separately samples the uniform
mask multiplier. Counting zero as refusal raises the latter bound to
`657/2^128 + h/2^256`. This experiment takes the inner tape and bridge
scalars as inputs. It covers the outer call only.

## Full Recovery on one typed log

[Recovery.loadSession](../../verification/Review/RSM4/Load.lean) binds
extraction, [honest acceptance](../../verification/Review/RSM4/Complete.lean)
and [zero knowledge](../../verification/Review/RSM4/ZeroKnowledge.lean)
to the same checked circuit and key. It also returns a placement and
a proof that it covers the circuit. Loading fails if the placement check
fails. The theorem applies to any covering placement. For a satisfying
witness, fix arbitrary honest pads, helpers and masks. The
[sender](../../verification/Review/RSM4/Session.lean) now runs the inner
program and bridge between the first commitment and the first fold.
Both see the same entry points and claimed values as the verifier.

| Per attempt | Refusal | Refusal or rejection |
|---|---:|---:|
| Outer call with a supplied claim | 432 | 656 |
| Inner searches | 31 | 31 |
| Bridge work search and two forbidden scalars | 3 | 3 |
| Full Recovery | 466 | 690 |

Divide the totals by 2¹²⁸ and add `h/2^256` once for the prior log.
The bridge charge already includes the zero mask multiplier. The 224
difference is the terminal singularity bound. The experiment uses the
same proof for publication and verification.

### Recovery extraction

[Recovery.load](../../verification/Review/RSM4/Extract.lean) fixes the verifier
key on successful certificate checking. The prover chooses the public
bytes, the first commitment identifier and the rest of the proof together.
The verifier runs the inner check and bridge on the same entry pin and
uses the basis from the first identifier for both outer links.

The extractor receives the statement bits, basis scalar, verifier exits
and compression history. Within 2⁵⁴ gates it must return a transfer
satisfying the original `Security.Opens` predicate on the submitted bytes.
For q total calls, including speculative queries, its failure probability
is bounded by `q/2^128 + 4q(q+1)/2^256`. This argument permits a malicious
choice of basis. It relies on successful loading and the existing trusted
native artifact checks.

## Observation of the full Recovery sender

[`Recovery.observerBound`](../../verification/Review/RSM4/RecoveryView.lean)
starts with the actual typed sender. An observer makes up to n prior
queries and chooses the placement, statement and witness. It can continue
querying after it sees the public trial identifier and either a message
or a refusal.

The comparison uses independent structured challenges, keeps the shared
compression table and scores a refusal as zero. The change in the
probability of a positive observation is at most
`466 / 2^128 + n / 2^256`. The first term pays for refusal. The second
charges for reuse of the public trial identifier. Both sides still run
the sender with the witness.

### Sampling the inner proof and bridge

For a satisfying witness on the selected placement,
[`Recovery.prefixLaw`](../../verification/Review/RSM4/Prefix.lean) rewrites the
second experiment exactly. It first samples the inner ciphertext, bridge
responses and search histories without the witness. The histories retain
failed trials before a successful nonce. The [continuation](../../verification/Review/Simulation/PrefixMove.lean)
attaches them to the actual commitment stamp and entry evaluations.
The bridge and the outer claim use the same weighted sum of the masked word.

The witness now enters through the word supplied to the outer continuation.
[`Recovery.prefixBound`](../../verification/Review/RSM4/Prefix.lean) therefore
keeps the same bound of `466 / 2^128 + n / 2^256` for the comparison with
the original typed sender. This is an intermediate step in the privacy proof.

## Released transcripts with shared compression

[Transcript.adaptive](../../verification/Review/RSM4/Adaptive.lean) lets a
typed oracle computation make up to n calls and select the public
parameters, linear equation, witness values and observer. Fix the three
position samples and the mixing and closing draws before sampling the
trial identifier. The equation must hold for every mask. The initial
and subsequent queries together have a budget of 2⁶³.

The [comparison](../../verification/Review/RSM4/OuterView.lean) scores a
released transcript by the observer’s output bit. Refusal contributes
zero. Both sides expose the full trial identifier and share compression
answers with the observer. The simulator uses a public solution of the
equation, fresh masks and simulated caches. Its advantage bound is
`95/2^128 + 2n(n+1)/2^256`. The [first term](../../verification/Review/RSM4/RawPrivacy.lean)
covers the exceptional basis, fold minors and compression comparison.
The second term accounts for prior queries.

The [fold law](../../verification/Review/RSM4/GuardLog.lean) moves the
public scalar tests to the challenge tape. The [link law](../../verification/Review/RSM4/LinkDraw.lean)
separates the positions and weights from the work searches. Both preserve
failed nonce answers. The [terminal law](../../verification/Review/RSM4/TerminalDraw.lean)
holds even for singular exits.

## Statistical zero knowledge

The [game](../../verification/Review/RSM4/ZeroKnowledge.lean) compares the
real sender with a [finite sampler](../../verification/Review/Observation.lean).
[`Recovery.zeroKnowledge`](../../verification/Review/RSM4/Simulation/Normalize.lean)
bounds the distinguishing advantage for **one attempt by 977 / 2¹²⁸**.
An observer makes prior queries, chooses a covering placement, public
statement and satisfying witness, and receives the trial identifier and
either a proof or a refusal. It can continue querying the same typed
oracle. The two phases together allow at most 2⁶³ queries.

The simulator receives only the placement, statement, prior oracle log
and trial identifier. It produces the outcome before the observer resumes.
On publication it preserves every previous reply. On refusal it returns
the original log. The theorem gives a finite sampler without a runtime bound.

### Where the witness disappears

1. [Sample the inner proof and bridge](#sampling-the-inner-proof-and-bridge).
   For each public path, the word used by the outer commitment satisfies
   the public equation for every choice of the remaining masks.
2. [Fix the challenge tape](../../verification/Review/RSM4/Simulation/FixedDraws.lean).
   Moving later choices earlier preserves the messages, failed nonce
   trials and local release tests. The [cache proof](../../verification/Review/RSM4/Simulation/Cache.lean)
   threads one compression history through all three trees.
3. [Replay the transcript](../../verification/Review/RSM4/Simulation/Playback.lean).
   The public disclosure determines the transmitted values, openings and
   oracle calls. The [bridge](../../verification/Review/RSM4/Simulation/Disclosure.lean)
   uses the same weighted sum as the outer claim. This lets the
   [outer comparison](../../verification/Review/RSM4/Simulation/Comparison.lean)
   replace the witness-dependent word by a masked solution computed
   from the public equation.
4. [Sample a complete outcome](../../verification/Review/RSM4/Simulation/Sampler.lean).
   Unsuccessful searches and failed release tests contribute no publication.
   Assign that probability to refusal. The [last step](../../verification/Review/RSM4/Simulation/Normalize.lean)
   applies the publication bound to both the observer and its Boolean
   complement, so accounting for refusal adds no second error term.

### Error accounting

Let n bound prior queries. The [combined proof](../../verification/Review/RSM4/Simulation/Released.lean)
charges the prior compression history once. The field comparison keeps
the sender's local tests in the replay and charges every tape outside
the sufficient mathematical conditions. This conservative estimate needs
no assumption that two implementations of the tests agree.

| Source | Contribution |
| --- | ---: |
| Refusal and replacement of structured draws | `466 / 2^128 + n / 2^256` |
| Exceptional field tapes | `415 / 2^128` |
| Basis, fold minors and compression simulation | `95 / 2^128` |
| Prior compression history | `2n(n + 1) / 2^256` |

For n at most 2⁶³, the two terms with denominator 2²⁵⁶ together fit
within one more unit of 2⁻¹²⁸. The bound includes singular terminal
exits. Verifier acceptance is a separate question.

Concrete BLAKE3, compiled Rust correspondence and multiple attempts
are outside this theorem.

## Local regression measurements

On arm64 macOS, run the release Recovery example with eight workers
and the same pinned circuit. Each process prepares the key once. Omit
the first proof from timings. All proofs verified. Times are medians
in milliseconds, and peak is the largest process footprint through
verification in decimal MB.

| Alternating batches | Version | Proofs timed | Prove | Verify | Peak |
|---|---|---:|---:|---:|---:|
| Two launches of ten per version | RSM3 | 18 | 182.8 | 7.73 | 203.8 |
| | RSM4 | 18 | 202.8 | 8.97 | 202.8 |
| Eight launches of four per version | RSM3 | 24 | 190.9 | 7.79 | 196.5 |
| | RSM4 | 24 | 193.3 | 8.29 | 195.1 |

The RSM3 batch medians alone varied from 153.5 to 199.9 ms in the
longer run. The short runs used ABBA then BAAB twice to reduce drift.
The difference in verification time merits a more stable comparison.

The following runs compare only the RSM4 prover guard. Both binaries
use the same wire format and verifier algorithm. In each block of eight
launches the order was ABBA BAAB, with A checking all coordinates and
B checking the suffixes. The first comparison overlapped other build
activity. The repeat started after the builds finished.

| Launches per version | Coordinates | Proofs timed | Prove | Verify | Peak |
|---|---:|---:|---:|---:|---:|
| Four of five | 1,041 | 16 | 249.6 | 10.46 | 191.5 |
| | 340 | 16 | 298.2 | 11.27 | 192.4 |
| Eight of six | 1,041 | 40 | 213.8 | 7.98 | 195.4 |
| | 340 | 40 | 211.7 | 8.51 | 190.0 |

The direction of the proving difference changed between runs. Even
the unchanged verifier measured slower in both. These timings do not
establish a performance improvement.
