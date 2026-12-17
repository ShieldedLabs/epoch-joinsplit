# Offline outer privacy

Start with the [two-stage shear](shear.md). This is the current candidate.
The remaining experiments record alternatives and counterexamples.

## Earlier three-stage alternative

For the unchanged basis, see the [sorted query check](guard.md).

This is a design experiment. The Rust basis and prover are unchanged. Run `python3 benchmarks/offline-privacy/check.py` with NumPy.
It takes no witness, circuit, sampled query positions or proof. The seed
chooses a reproducible evaluation point. Only an exact nonzero evaluation
counts as evidence.

## What is fixed

Fix any valid statement and witness, any public bridge data independent
of the field draws below, and **any** three sets of distinct positions of
sizes 56, 38 and 11. In the ideal public-coin model those sets can be
drawn in advance independently of the field challenges. The aim is a
uniform bound over fresh field draws, for each such choice. A verifier
choosing arbitrary challenges adaptively is outside this argument.

In the current basis, evaluation at zero reads coefficient zero. If both
of the first two stages open at zero, the first folded opening gives the
same value as lane zero of the second opening. The second folded value and
its other lanes determine lane zero for nonsingular folds. This dependence
holds for every choice of mask weights. One generic numeric determinant
for one query set cannot settle the other sets.

## Change to test

Draw one fresh uniform public field element z before commitment. Treat zero
as a bad draw. In each stage write t for its query count. Before encoding
each lane c, change only its first t coefficients. For j below t use

    (c[j] + c[TAPS[stage][j]]) / z    in stages one and two
    c[j] / z                         in stage three.

All indices are zero based. Higher coefficients stay unchanged. The fixed
indices in [check.py](check.py) are at least t. This invertible change
preserves the ordinary RS space and commutes with linear lane folding.
Apply it also to the old-domain evaluation of the folded word, including
the final terminal evaluations. Keep OOD, sumcheck and inter-stage words
in their original coordinates. The production transpose and terminal
verifier would need the corresponding changes. The coefficient updates
touch 1,856 field elements across three commitments. No rank calculation
is needed by this proposed prover.

## Why query positions drop out

For any t positions the ordinary RS evaluation block is [B C], where B
uses degrees 0 through t−1. B is invertible by interpolation. Split c into
low and high parts l and h. Let U select the indicated high coefficients
(or zero at stage three). On the new basis, multiplying the vector of
openings by z times the inverse of B gives

    l + U h + z (B⁻¹ C) h.

This is an invertible change of observations for every nonzero z. Its
**polynomial extension** at zero is independent of the positions. No
encoder divides by zero. The same normalization works for the two
folded links. The taps exceed the support of every nonzero-index lane
on mask differences, so only the links require explicit tap terms in
the calculation at zero.

## The certificate

Replace fresh endpoint pairs by a slope and a projected value, and
replace each anchor answer by its final projection using its slopes.
The 32 final projections together with the 96 tail coordinates can be
replaced by the 128 terminal values when the head matrix is invertible.
These are reversible linear operations. Use the 2,247 independent
coordinates and append the mask at flat address 405504. Call this square
matrix on mask differences A.

Only the 26 sumcheck coordinates use the public mask weights. The running
coefficient vector starts with the application coefficients plus the
nonzero mask multiplier times the scattered weights. Folding is linear.
Link and OOD additions to that vector are independent of the weights.
Thus the part of det A homogeneous of degree 26 in the weights is computed
by keeping just the mask contribution throughout. The multiplier factors
out 26 times and can be set to one for this test. Application terms cancel
from this top part even when they depend on the instance. This requires
independence of the public mask weights from those terms.

The script evaluates that top part at formal z = 0 using the AES field
of 256 elements, a subfield of the 128-bit binary field. It checks the
terminal head rank 32 and augmented rank 2,248. This witnesses a nonzero
polynomial simultaneously for every eligible fixed query set.

For leaf hiding take the column of adj(A) for the spare. At the test point
solving with spare one gives this column up to a nonzero scalar. For each
stage take the shortest nonzero-index lanes, supported below degree t+b.
The script checks rank b on their coefficients of degrees t through
t+b−1, with b equal to 1, 1 and 2. The same top-part argument applies to
each chosen b-by-b minor of the adjugate direction, now in weight degree
26b. A combination of those lanes then has degree exactly t. It vanishes
on the t openings and cannot vanish anywhere else. This proves movement
simultaneously at all hidden positions on good field draws.

## Lean status

The [outer theorem](../../verification/Privacy/Offline.lean) now uses the
actual field transcript and four fixed lanes. The older three-stage
calculation below has a different degree budget.

## Candidate bound and limits

Use independent uniform field draws for z, the 13 folds, OOD coordinates
and public mask weights. Draw the mask multiplier independently. In the
top part the opening degrees sum to at most
840·1 + 56·5 + 570·5 + 38·9 + 341·9 = 7,381. The 248 remaining OOD
coordinates cost at most 20 each, the 26 sumcheck coordinates cost
twice the sum of 2i+1 for i from 0 through 12, and 128 terminal values
cost 13 each. Thus D = 14,343 bounds the top determinant degree.
The three movement minors cost at most 4(D+13) together, including the
folds of the adjugate column.

More precisely, first consider the top determinant and top movement
minors as polynomials in the weights. For each choose one nonzero
coefficient. For weight degree k the coefficient has degree at most the
stated degree minus k in the other field draws. Apply Schwartz–Zippel to
that coefficient, then condition on the other draws and apply it to the
actual polynomial in the weights with arbitrary weight-independent lower
terms. The two bounds add to the stated degree divided by the field size.
This order avoids any degree assumption on the application terms.

Allow 32·7 for the terminal head, 26 for folds equal to zero or one,
and two for zero scale or mask multiplier. The resulting union bound
for these algebraic exceptions is 72,019 / 2^128. This is a design
calculation pending review, separate from leaf-oracle guessing, grinding,
other aborts and the Fiat–Shamir implementation. The script does not prove
the degree calculation, the reconstruction of omitted fields, the
challenge distribution or correspondence to Lean or Rust. Before
removing the current release check, the new basis must be integrated
with the actual sender, verifier, extraction and privacy experiments.

## Can the encoder stay unchanged?

Run `python3 benchmarks/offline-privacy/alternatives.py` for a comparison
under the affine-view assumption. These are experiments only.

**Unmodified protocol.** At an old position below twice the next width w,
the upper basis coordinates evaluate exactly as at position zero or one
of the next domain, according to the quotient by w. This follows from
the normalized subspace polynomials vanishing on lower basis directions
and taking value one on their own direction. So if the old sample includes
an index in [w,2w) and the next sample contains 1, the old folded opening
is a known combination of the next leaf's lanes. The same holds for
[0,w) and 0. The observer reconstructs lane zero from the folded opening
(or terminal table). These are dependencies for any layout. They prevent
the desired square bijection. They do not demonstrate witness leakage.

With independent uniform subsets within the ideal experiment, the union
of these two events has probability about 2.48e-7 at the first link and
7.77e-7 at the second. Excluding zero alone misses the second fiber.
Changing the sampler to exclude all these events would still require
proving the remaining sets sufficient and revisiting extraction's query law.

**Domain scaling.** Collapsing the evaluation domain toward zero and
interpolating gives low coefficients in the limit. With the identity
links this test has rank 2,154. In fact the 94 folded low coefficients
are redundant in this specialization. For each old index j below the
old query count, the next stage's low nonzero lanes and its successor
determine j by lane-zero recovery, working backwards from the terminal.
This obstruction concerns that specialization only.

**Change just the links.** Keep the RS code, domain, sampler and the
word within each stage unchanged. Draw one nonzero public scalar z.
Use the bit costs G in the script. Let g(i) denote the sum of costs
of the set bits of i for the corresponding stage. On the possible mask
addresses of each folded word, exchange each low j with TAPS[j], giving
a permutation p. Both members of every pair are in this support.
For next width w the new link transfers each such address by

    next[p(j)] = z^(g_next(floor(p(j)/w)) - g_old(j)) * old[j].

Other addresses pass through. The linear claim uses the reciprocal factor
and the same permutation. Include the old-domain and projected OOD terms
in the old coordinates before applying that dual map.

To see the proposed specialization, write each lane coefficient at index
i of a mask difference as z^g(i) times a new variable. Use reciprocal
scaling on the top weight terms. The powers cancel in the pairings and
commute with the within-stage folds. In these variables the link is a
pure permutation. For OOD evaluation, each high bit of cost d can use a
homogeneous pair (a,b z^(-d)) in place of (a,b), clearing the common
normalization. Within-stage lane bits are unchanged. After interpolation
on the t positions, every high coefficient j contributes to low coordinate
i with a factor z^(g(j)-g(i)). The script checks that all those exponents
are positive. Setting z formally to zero leaves the low coordinates.
For movement, scaling each high coefficient index by its own nonzero
factor preserves the rank of the high-coefficient minor.

The script checks full rank and movement at this specialization and
replays the spare independently on dense words. The link variant requires
a separate degree analysis including negative powers and OOD denominators.
The prefix proposal's bound does not carry over.

The practical concern is verification. Changing 1,316 and 688 folded
entries puts 176,128 initial addresses on paths through a changed link
operation. This is a dependency count, not an operation count. The
[terminal contraction](../../src/frobenius/evaluate.rs) currently exploits
a product of fold weights. A link change needs a new contraction or
corrections for those paths. The prefix proposal keeps that product intact.

## Screening query positions on the unchanged basis

This experiment rules out two tempting shortcuts. A failed square rank
test defeats this particular bijection argument. It does not prove leakage.

* **Exclude 0 and 1.** For w equal to the next width, take an old x in
  [2w,4w). Its high basis coordinates are (u,1,0,…). Next positions
  2 and 3 give (2,1,0,…) and (3,1,0,…). Each lane evaluation is affine
  in u, so these two leaves determine the old reading. The two links
  hit this pattern with probabilities 3.49e-11 and 5.91e-11 respectively.
* **Limit local clusters.** Even two positions per occupied block can be
  too many. At 2i and 2i+1 all basis coordinates except the first agree.
  Adding the two readings U+xV and U+(x+1)V recovers V. The odd
  coefficients alone support only 319 or 216 mask coordinates. The
  [image comparison below](#mask-image-versus-full-image) accounts for
  each observation of those coordinates.

[filter.py](filter.py) considers a stronger rule. In samples one and two
allow at most three positions beyond the first in each occupied block
**summed over all blocks** of width 16 and 32 respectively. In samples
two and three omit 0 and 1 and take at most one from each aligned pair
below 64. The script checks a necessary dimension inequality for low
prefixes and bands [B,2B) of power-of-two size B. The old upper-coordinate
functionals on each such range span at most B dimensions per lane since
all high bits from log₂ B on are fixed. Each of m new readings there
removes a dimension from that span by interpolation. The remaining rank
is at most the smaller of B−m and the lane's free dimension. Staying
below this upper bound cannot establish independence.

The honest sender can skip a whole candidate in
[positions](../../src/outer/exchange.rs) and try the next nonce. Keep
the verifier unchanged and charge every attempted nonce in extraction.
[Disclosure.average](../../verification/Ironwood/Outer/Disclosure.lean)
then still concerns the original tagged draw. The simulator must perform
the same public filtering. The ideal independent-draw estimates bound
extra expected query grinding by 0.000001%, 0.0293% and 0.0169%.
These are nonce counts, not wall times.

[query_probe.rs](query_probe.rs) uses the production rank checker with
the top weight contribution. It checks 512 pseudorandom and 256
structured eligible examples. The 96 forced failures and 64 passing
controls outside the filter illustrate its conservatism. The probe
constructs eligible examples incrementally for stress testing. Only the
whole-candidate rule is used in the probability calculation. Neither
test proves a common nonzero specialization or movement for all
eligible sets. The production check remains necessary on this evidence.

Run from the repository root. The scratch copy gives the probe access
to private Rust modules without adding an interface to the library.

```sh
python3 benchmarks/offline-privacy/filter.py
mkdir -p target
lab=$(mktemp -d "$PWD/target/query-probe.XXXXXX")
cp -R Cargo.toml Cargo.lock src "$lab/"
ln -s "$PWD/fixtures" "$lab/fixtures"
cp benchmarks/offline-privacy/query_probe.rs "$lab/src/outer/experiment.rs"
echo 'pub mod experiment;' >> "$lab/src/outer/mod.rs"
echo 'fn main() { epoch_joinsplit::outer::experiment::run() }' > "$lab/src/main.rs"
CARGO_PROFILE_RELEASE_LTO=off cargo run --manifest-path "$lab/Cargo.toml" --locked --release
```

## Mask image versus full image

Fix the public claim and the challenge tape. Let D be the difference
map for the outer field transcript. Let M be the mask subspace and H
the kernel of the public claim. Since M lies in H, the condition for
uniform simulation over all solutions of that claim is

    rank(D restricted to M) = rank(D restricted to H).

The simulator can run on a public solution plus uniform masks. The
actual placed witness differences may span less than H. A strict gap
here invalidates the general outer claim argument, without exhibiting
two different valid JoinSplit witnesses. The production release check
also rejects the singular examples.

[image.rs](image.rs) uses all 2,248 masks, including the spare. Its
coordinates are the 2,247 fields described above. At fixed claim the
announcement is recoverable by reversing the running sumcheck target,
since all the mix terms are known and the mask multiplier is nonzero.
The probe checks the terminal head and uses both the homogeneous weight
part alone and a synthetic dense application with OOD and link mixing.
The application vanishes at mask addresses before the weights are installed.

For each stage, eliminate opened evaluations by interpolation and solve
for lane zero in terms of the next word. Pivot the remaining forms on
the other lanes. Carry every unpivoted combination as a linear form on
the next word. Only combinations left after the last stage represent
lost dimensions, since the terminal word is observed. In the full-input
calculation the first stage already has full local rank using masks.
Any second word is reachable by changing the first lane. For a nonzero
synthetic claim, an independent direction on the last pair of input
coordinates can correct the claim without changing the folded word.
The probe checks this condition. Local masks can then correct the
first-stage observations. All later stages use the full input space.

| Cases | Configuration | Mask rank | Full rank | All hidden leaves move |
|---|---|---:|---:|---|
| 0, 6 | Ordinary sample or one pair below threshold | 2,247 | 2,247 | Yes |
| 1–3 | Single collision at 0, 1, or the band [2,4) | 2,246 | 2,246 | Yes |
| 10 | Both 0 and 1 collisions | 2,245 | 2,245 | Yes |
| 7 | Nine pairs at link one or ten at link two | 2,246 | 2,247 | Yes |
| 4, 5 at link one | Half of two blocks with position 2 open, or one entire block | 2,247 | 2,247 | No |
| 4, 5 at link two | Same two patterns | 2,239 | 2,246 | No, yes respectively |
| 8 | Five consecutive hits per block, links one and two | 2,233 / 2,241 | 2,247 | Yes |
| 9 | Five spaced hits per block, links one and two | 2,247 | 2,247 | No / yes |

Each positive leaf result uses a direction in the kernel and an exhaustive
scan with the production encoder. For a negative result the probe checks
a stationary unopened leaf against a basis of the whole mask kernel.
In cases 4 and 5 at the first link the entire third word is stationary.
These are fixed-tape computations. They establish neither an overall
error bound nor a Lean theorem.

## Counting an obstruction

Take an aligned pair 2i, 2i+1 in an old sample. The two folded answers
differ by an evaluation of the odd part V of the next input, since the
old basis coordinates above bit zero coincide. The next sample reveals
all odd lanes. Each anchor value and its slope determine the odd endpoint,
and each fresh pair includes that endpoint. Finally, subtracting the
first sumcheck constant from the running target gives the odd dot product.

| Next stage | Odd mask dimension | Current openings | OOD | Dot product | Pairs to exceed dimension |
|---|---:|---:|---:|---:|---:|
| Second | 319 | 8 × 38 | 6 | 1 | 9 |
| Third | 216 | 16 × 11 | 30 | 1 | 10 |

This counts observations of V alone. The slope U+V also involves even
coordinates, so simply assigning the odd mask budget to the slope
would be unjustified.

For t positions uniformly sampled without replacement from N, exactly
k complete pairs occur in

    choose(N/2,k) choose(N/2-k,t-2k) 2^(t-2k)

of the choose(N,t) subsets. Run [pairs.py](pairs.py) for the exact tail
calculation and a sufficient event for a strict gap. The two tails are
about 2^-107.37 and 2^-115.75. These bound only this pair pattern.

Here is the argument for the sufficient event, in the ideal independent
public-coin experiment before any release check. Fix the public linear
claim before the outer fold and weight draws, with zero coefficients
at mask addresses. Use an independent nonzero mask multiplier.

1. Require exactly k pairs in distinct aligned blocks of the next width
   w. Conditional on k, the k full pairs are a uniform subset of the N/2
   pair indices. The fraction in distinct blocks is
   choose(N/w,k) (w/2)^k / choose(N/2,k).
2. Restrict the old readings to lane 1. The first k degrees in this lane
   are products of the old normalized coordinates starting at bit log₂ w.
   They have degrees 0 through k−1 in the first such coordinate, by the
   quadratic recurrence. Its kernel on the old domain is precisely the
   first w points. Distinct blocks therefore give independent readings.
3. After i new readings on this lane, extend to the first k+i+1 degrees.
   There is a nonzero polynomial of degree at most k+i annihilated by
   those k+i forms. It already vanishes at i sampled positions. At most
   k remaining positions can fail to extend independence. Sum k/(M−i)
   over the draws in the next domain of size M. The other odd lanes
   contribute independent interpolation blocks on those same positions.
4. Each OOD evaluation extends the span except with probability at most
   d/2^128, where d is the number of remaining bits in V. Evaluate any
   nonzero vector annihilated by the previous forms as a multilinear
   polynomial. The first OOD form also has a nonzero coefficient outside
   the odd mask prefix except with that same error bound, by testing
   one fixed coordinate there.
5. There are now as many independent forms as odd mask coordinates,
   and their span differs from the coordinate subspace on that prefix.
   At each odd mask address the public dot product has an independent
   weight from the corresponding original address with all prior lane
   bits zero. Its multiplier is nonzero unless a prior fold is one.
   Condition on all other weights. This last form extends the span
   except with probability at most 1/2^128.
6. The full odd word is reachable even at fixed public claim unless
   that claim lies in the pullback of the odd-word forms. For a nonzero
   claim this requires a fixed nonzero pair of its coefficients to be
   proportional to (1−r,r) at the first fold, costing at most 1/2^128.
   The zero claim imposes no restriction.

Thus for the broad outer relation the probability of a strict image gap
is at least 4.76e-33 from the first link alone, under those hypotheses.
This lower bound cannot be used as an upper bound on all other failures.
An honest sender could reject these pair counts using sorted indices,
charging each nonce as above. That still leaves other clusters and the
separate hidden-leaf condition to settle.

To reproduce the image experiment from the repository root, run

```sh
python3 benchmarks/offline-privacy/pairs.py
mkdir -p target
lab=$(mktemp -d "$PWD/target/image-probe.XXXXXX")
cp -R Cargo.toml Cargo.lock src "$lab/"
ln -s "$PWD/fixtures" "$lab/fixtures"
cp benchmarks/offline-privacy/{image,guard,shear}.rs "$lab/src/outer/rank/"
echo 'pub mod image;' >> "$lab/src/outer/rank.rs"
echo 'pub fn image_probe() { rank::image::run(); rank::image::guard::run(); rank::image::shear::run() }' >> "$lab/src/outer/mod.rs"
echo 'fn main() { epoch_joinsplit::outer::image_probe() }' > "$lab/src/main.rs"
CARGO_PROFILE_RELEASE_LTO=off cargo run --manifest-path "$lab/Cargo.toml" --locked --release
```
