# Outer privacy with one offline test

[Start in Lean](../../verification/Privacy/Offline.lean) at
`allQueries`, `Certificate`, `score` and `check`.
This is a proposed encoding. The shipped sender still checks every tape.
Lean verifies the implication from the certificate to privacy.
The public coefficient updates, individual degree bounds and algebraic
nonvanishing argument below remain a human review with exact finite-field
calculations. The review starts at [AuditRSM2.lean](../../verification/AuditRSM2.lean).

## Protocol and experiment

Fix any public linear claim supported off the masks and any satisfying
word. Fix arbitrary sets of 56, 38 and 11 distinct positions on the
three respective domains. The sets can overlap across stages. Use fresh
independent uniform field draws for the public coins and all 2,248 private
masks. Include an independent public scalar z before the first commitment.

At each of the first two stages, across all lanes, perform

    c[j] ← c[j] + z c[tap[j]]     for 0 ≤ j < query count.

Take the last 1, 32, 16, 7 odd slots of the next four mask prefixes for
the first stage, and 2, 20, 10, 5, 1 of the next five for the second.
Skip the last slot of the final prefix to reserve the spare. Undo i
folds by shifting left i bits. See `Taps.tails` in
[MaskSupport.lean](../../verification/Privacy/MaskSupport.lean).
Lean checks that these taps miss nonzero-index lanes on mask differences
and proves the interpolation identity for arbitrary distinct positions.

Use the same z and these [indices](shear.rs) in both commitments,
their openings and the evaluation of each folded word on its old domain.
Use the corresponding transpose for mixing these evaluations. Keep the
folds, multilinear OOD points, sumcheck, interstage words, final encoder
and terminal reconstruction unchanged. One application undoes another
in characteristic two. This preserves the RS image for every z. In
particular, the existing decoder's inverse basis includes this operation.
No query filter or extra transmitted field is required in the interactive
model. A Fiat–Shamir implementation would need a new transcript domain,
a source for the precommitment draw and review of the resulting challenge law.

The simulator solves the public claim once, adds fresh masks and computes
the same field messages. It queries the indexed leaf oracle on opened
leaves and samples the other digests. It runs the public parent function
on the resulting tree. The Lean bound is (a+b+65284)/2^128, where a
and b cover the prior and observer leaf queries. The term below 2^-112 covers
exceptional field draws. A chosen bad field tape, correlations with the
positions, grinding, raw hashing, and the inner protocol are outside
this statement.

## Reconstructing the omitted information

Use as reconstruction factor the product of the mask multiplier α,
r(1+r) for all 13 folds and the determinant of the 32 by 32 terminal
head. The terminal determinant is nonzero as a polynomial. The 32
suffixes can be specialized to the first 32 Boolean addresses, giving
an identity matrix. This factor is only for analysis.

Lean proves `Equations.replay` for a claim-zero difference minus arbitrary masks with
all 2,247 wire fields zero. Entry answers, slopes and endpoint pairs vanish.
Projection therefore gives zero at every exit. The last 32 projections
and zero terminal tail force the entire terminal word to vanish.
All last folded evaluations are consequently zero. In stages one and
two the folded evaluations are already on the wire. Each missing lane
zero follows by dividing by the product of the corresponding (1+r)'s.

The initial running pairing equals α times the mask announcement
because the public claim vanishes on the difference and the mask space.
The two sumcheck coefficients sent at each step are zero. The remaining
linear coefficient is the current pairing in characteristic two. Thus
a fold multiplies the pairing by r. Every added OOD and link evaluation
is zero. The final pairing is zero because the terminal word is zero.
Cancel α and the folds to recover the zero announcement. This establishes
replay for every choice of public mixing coefficients with the stated
fold and multiplier conditions.

## Why the score polynomial is nonzero

Work in rational functions of the field draws. A nonzero rational
specialization witnesses formal nonvanishing. No prover evaluates a
limit. Changing independent output coordinates by an invertible map
preserves invertibility and the normalized kernel direction. Cramer's
numerator then changes only by a nonzero scalar.

1. Retain the top homogeneous contribution in the independent public
   mask weights. Exactly 26 sumcheck fields depend on them, each affinely.
   In these fields keep just the folded mask weights and drop the common
   factor α. This is valid also for each entry of the Cramer column,
   since its right hand side is zero on the 26 fields. Compute in wire
   coordinates before the fixed packing isomorphism. This step removes
   the public claim and all mix offsets.
2. Replace each endpoint pair by its slope and projected value. Replace
   each anchor answer by its exit projection using the slopes. Together
   with the tail, the 32 final projections become the 128 terminal values.
   This uses only invertible substitutions. For a homogeneous solution
   set the terminal word to zero and work backwards at fixed exit.
3. In each nonzero-index lane, the mask coefficients form a prefix.
   In stages one and two these prefixes miss every tap. Thus the only
   dependence on z left is in the 94 old-domain folded readings. The
   highest z coefficient in each group is the low RS evaluation matrix
   times its tap vector. This matrix is invertible for **every** distinct
   sample by interpolation. It suffices to impose those individual
   coordinate constraints on the next word. No old-domain location
   appears in them.
4. With the exit fixed, eliminate lane zero by the nonzero fold weight.
   In each other lane interpolate the first t coefficients from its
   t zeros and the higher coefficients. The remaining dimensions are
   44, 106 and 219. Their equations consist of 44, 50 and 180 side
   observations, 0, 56 and 38 taps, and the one final spare. Address
   405504 is the unique preimage of 1584 at stage three. Fixing one
   fixes the other up to a nonzero fold factor.

For each block independently, multiply degree j variables by u^j,
scale the current public weights by u^(-j), and scale the high suffix
odds at bit i of j by u^(-2^i). Clear common point normalizations.
The two pairings at each fold are unchanged because they pair equal
degrees. The OOD forms are unchanged by the odds scaling. Previous
folds can supply arbitrary active weights by choosing one preimage per
address. The incoming projected points have free suffixes. Each fixed
coordinate equation changes only by a removable monomial. After
interpolation, a pivot of degree k<t receives contributions of degrees
j≥t with factors u^(j-k), all zero at formal u=0. This leaves the
low-zero blocks in [response.py](response.py). Their ranks are 44, 106
and 219. For the last block, setting the spare to one gives the minor
[[109,20],[204,160]] in the AES subfield at degrees 11 and 12 of
lanes 17 and 19. Row scalings and normalization of the spare preserve
its nonvanishing. Passing from the degree-ordered RS basis to the actual
top monomial coefficients is triangular with nonzero diagonal.

## One direction moves every hidden leaf

To propagate the last direction to each earlier stage use the first
fresh point of the first fold. In that block change the slope and
projection to (U+V,V). Replacing the first by the designated leader
still gives full rank in the offline calculation. This is the cofactor
for the response of that leader to U with V fixed. The local scaling
argument applies to this replacement as well.

Now vary the point's high odds at bit 10 of the degree in stage two,
then bit 9 in stage one. Only the forced lane-zero contribution to U
can see this bit. All other lanes and their lane-zero corrections are
too short. The point retires locally, and mix additions were removed in
the top weight term. Thus the exit and the other equations are unchanged.
The coefficient of the varied odds in U is nonzero as a polynomial in
the other odds. Distinct exit addresses give different monomials and
one nonzero address has this bit set. That address is 1584 in the
last word and then 623 in the middle word. Multiplying by the nonzero
response gives a nonzero leader at 623 and then 897. The leader can
depend on the other odds, which does not affect this argument in a
polynomial domain.

Each nonzero test can use a different specialization. Their product is
nonzero over the common polynomial ring. This proves the four factors
of the score survive in succession at the tap limit, in the highest
z contribution and in the highest mask-weight contribution. The actual
score therefore has a nonzero polynomial lift for every fixed sample.
Lean cancels degree 12 on the last two lanes and uses the opened roots
to prove simultaneous movement at all remaining locations.

## Total degree

The 840, 570 and 341 nonzero-lane fields cost 0, 4 and 8 each on the
mask space. The 56 and 38 link fields cost 5 and 9. The 31 anchors
cost at most 20 each, and the other 249 OOD fields at most 19 since a
slope or endpoint drops a bit. Terminal tail fields cost 13 each.
At fold i starting from zero, each sumcheck field costs i plus the
degree of the current public coefficient. This starts at 2. After
fold number j starting from one, take the maximum of the previous
degree plus one, 1+20−j for fresh mixes and 2 for link mixes.

These bounds sum to 13,001 for a determinant term. The same applies
to Cramer's numerators. The leader factors use four such numerators
with an additional 4+8+2·8 fold degrees. The reconstruction factor
costs 32·7+26+1. Lean derives the total of 65,284 from these entry bounds.
The calculation bounds a polynomial on the joint independent draws.
It does not treat an observed random tape as a certificate.

## Reproduce

Run `python3 benchmarks/offline-privacy/response.py` with NumPy for
the exact finite checks. Run `./check rs-privacy` for the existing
release tests and the Lean audit. The [scratch Rust comparison](README.md#counting-an-obstruction)
also runs the modified encoder via `rank::image::shear::run()`. The Rust trials exercise the actual
commitment, opening and deferred transpose, plus square lifts and scans
on synthetic tapes. They are regression tests only.

## Experimental wire

A separate local TS02 prototype sends z as 16 bytes before the first
root, drawn from a domain-separated derivation of the prover seed. This
avoids relying on a draw from the public-input-only transcript, which
repeats for the same statement. A draw derived from the first root
comes too late because that commitment already uses z. The
verifier uses the received z even if zero. Every value specifies an
invertible basis. The fixed part of the proof grows by 16 bytes. Different
challenge sets can also change the number of siblings. This prototype
tests integration only. It does not establish the ideal sampling law
for the Fiat–Shamir prover or its private XOF.

On the same Recovery fixture and eight-worker release build, four alternating
batches of nine runs per variant gave the following medians after dropping
the first run of each batch. Each proof was verified. Key preparation was
outside the timing. The outer time is the existing residual wall time after
witness and inner/bridge work.

| Variant | Outer ms | Full prover ms | Verifier ms |
|---|---:|---:|---:|
| RSM2 with release check | 82.400 | 170.649 | 6.665 |
| TS02 prototype without release check | 76.116 | 166.031 | 6.706 |

The 32 measured runs per variant used fresh randomness. In an earlier
run that overlapped with other checks, the respective outer medians
were 87.394 and 81.749 ms and the full medians were 180.295 and
179.127 ms. The outer time improved in both runs. The end-to-end
difference was small compared with run-to-run variation. Unit tests
include an extra full replay in the RSM2 audit, so timing those would
overstate the savings.

[ts02.patch](ts02.patch) contains the isolated experiment, including a
new domain, wire tag and fixture. It bypasses the audit in the scratch
sender. The original rank module is deliberately left available for
comparison, which produces unused code warnings. Do not use
this experimental wire to issue proofs. To repeat the comparison after
`./check prepare`, run the following from the repository root.

```sh
lab=$(mktemp -d "$PWD/target/ts02.XXXXXX")
cp -R Cargo.toml Cargo.lock src fixtures examples "$lab/"
for dir in benchmarks circuits tests; do ln -s "$PWD/$dir" "$lab/$dir"; done
(cd "$lab" && patch -p1 < benchmarks/offline-privacy/ts02.patch)
cargo test --manifest-path "$lab/Cargo.toml" --release --locked --lib -- --include-ignored
cargo build --release --locked --example recovery
cargo build --manifest-path "$lab/Cargo.toml" --release --locked --example recovery
for variant in base new new base base new new base; do
    exe=target/release/examples/recovery
    if [ "$variant" = new ]; then exe="$lab/$exe"; fi
    "$exe" 8 9
done
```
