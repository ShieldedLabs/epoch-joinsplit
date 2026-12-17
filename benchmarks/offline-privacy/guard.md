# A sorted query check on the unchanged basis

**Experimental. Keep the production release check.** The calculation below
handles a restricted family of linear dependencies. It leaves open the
joint rank with all inherited readings and the existence of a direction
moving every unopened leaf.

## Candidate rule

[The proposed sender check](guard.rs) scans each sorted candidate once.
Take d = 2 at stage one and d = 4 at stage two. In each sample require

* at most one position per aligned block of size d, and
* at most two repeats in total when grouping by aligned blocks of size
  8d. A group of three counts as two repeats.

No third-stage filter is needed for this argument. A failed candidate
would cost another nonce. Keep the verifier and the per-attempt
extraction accounting unchanged. The simulator must use the same public
rule. [Exact subset counts](guard.py) give 0.1471% and 0.8133% extra
expected attempts, averaging 0.3201% over three equally priced searches.
These calculations condition on a successful distinct draw and use the
ideal independent public-coin law.

The full [image comparison](image.rs) checks the original counterexamples.
The new stress cases include consecutive upper indices, dyadic strides,
maximally occupied blocks and overlapping low bands. All 108 cases had
equal ranks and passed the production encoder scan of every unopened
leaf. In 60 cases both ranks dropped, exactly as predicted by public
redundancy. This is a regression test, not a bound on unseen inputs.

## Local result

Consider one link. Freeze the next stage's folded output and all its
opened leaves. Before imposing its sumcheck and OOD equations, consider
the inherited readings as linear forms on the remaining masks. Omit
readings already determined by a complete low band of public openings.
With the guard, **any six or fewer** of the remaining forms are independent
except on a set of ideal challenges of probability below 2^-123 over
both links. This is a mathematical argument with finite checks, outside
Lean. The bound is only for this local statement.

| Link | Old readings | New width w | New openings t | Selected lanes | Common prefix n | h = n−t |
|---|---:|---:|---:|---|---:|---:|
| 1 | 56 | 16 | 38 | 2,4,…,14 | 48 | 10 |
| 2 | 38 | 32 | 11 | 4,8,…,28 | 22 | 11 |

These lengths follow by counting the marked addresses in each lane.
Lane zero contains the same prefix. Changing any selected lane by a
polynomial of degree below n that vanishes on the openings is legal.
Subtract its folded contribution in lane zero to preserve the exit.
Exclude fold challenges equal to one so the lane-zero weight is nonzero.

### Which upper-coordinate readings survive interpolation?

Let B be the old normalized RS basis and C the new basis. An old index x
in block i = floor(x/w) induces a functional

    F_i(C_j) = B_(wj)(x).

The product formula for the old basis gives B_(wj+a)(x) = B_a(x) F_i(C_j).
The functional is constant throughout block i. For i below 16 define
the band to be {0} for i = 0, and [b,2b) otherwise, with b the highest
power of two at most i.

[gram.rs](gram.rs) checks all 65,536 and 8,192 possible blocks. For each,
it forms the 11 by 11 matrix F_i(X^(j+k)) for j,k from 0 to 10. Its rank
is 11 for i at least 16, and the band size otherwise. A representation by
r point evaluations has rank at most r, by factoring each summand as one
outer product. For small i the program also checks membership in the span
of the band. The check extends to higher degrees since both sides vanish
on all basis indices at least 16. As the band size is at most h, the union
of the band and the t sampled nodes has size at most n. Interpolation
makes those distinct evaluations independent. Hence the small reading
is redundant exactly when the entire band was opened. In this case it is
redundant even on unrestricted words.

For a large i every representation needs at least 11 nodes. Suppose F_i
is representable on the t sampled nodes. Remove h nodes with nonzero
coefficients. The remaining t−h nodes determine the omitted set uniquely.
Two different completions would give two representations on a union of
size at most t+h = n, contradicting interpolation. Thus among all t-subsets
of a domain of size N at most choose(N,t−h) can represent F_i. Divide by
choose(N,t) and by the new sample's acceptance probability, then sum over
the old readings. This costs at most 2^-123.57 and 2^-156.50 respectively.
This argument uses many draws together.

### Why six readings?

On the seven selected lanes, an inherited reading factors as F_i restricted
to the vanishing polynomials, times a vector of seven lane coefficients.
The latter is the old low-coordinate vector projected along the fold
weights to eliminate lane zero. Thus independence of the projected
vectors suffices, provided each restricted F_i is nonzero.

Before projection the eight coordinates, including lane zero, are
the square-free monomials in three successive normalized coordinates
X,Y,Z, starting at bit log₂ d. Along the old domain Y is a normalized
quadratic in X and Z a normalized quadratic in Y. These monomials give
a basis of degrees 0 through 7 in X. The guard gives distinct X values
and at least four distinct Y values among any six, with at most three
equal Z values. Six vectors are independent by interpolation.

Projection loses rank exactly when the normalized fold vector belongs
to their span. Its eight coordinates are the same monomials in three
independent ratios r/(1+r), each uniform outside one field value. The
annihilator of the six vectors has a basis P,Q given by the degree-six
product of the six root factors and that product times X, expressed
in this monomial basis.

Here is a direct common-factor check for the resulting trilinear forms.
In a product of multiaffine polynomials the factors use disjoint variables.
A nonconstant common factor cannot use X, since then the two quotients on
the curve have even degrees, whereas their degrees differ by one. A
factor using only Y and Z has curve degree 2, 4 or 6. Its roots must be
among the six distinct roots of P.

* Degree 6 would give a cubic in Y vanishing at four distinct values.
* Degree 4 would require four equal Z values.
* Degree 2 leaves a degree-four quotient in X,Z. Its coefficient of X
  must vanish since multiplying by X must again use degrees 0,1,4,5
  in the X,Z basis. The quotient would again need four equal Z values.

Therefore P and Q are coprime. Write them as A+XB and C+XD in Y,Z.
At least one depends on X. The determinant AD−BC is nonzero by coprimality
and has total degree at most four. For a field of size q there are at
most 4q candidate pairs (Y,Z), each allowing at most one X unless all
four coefficients vanish. There are at most two such exceptional pairs.
Indeed the coefficients are bilinear. If any depends on Z, some two
have a nonzero coefficient determinant in Y of degree at most two,
otherwise they share a linear factor in Z over the rational function
field and hence a polynomial factor. For each exceptional Y the four
cannot all vanish identically in Z, since that gives a common Y factor.
If none depends on Z there is no common zero.

Sum 6q/(q−1)^3 over all six-subsets, including those containing redundant
readings so that smaller sets extend to six. Add 9/q for singular fold
weights and the two completion bounds above. [guard.py](guard.py)
computes the stated local bound. No independence between these exceptional
events is required.

## Separate side-equation calculation

At fixed exit and openings, [guard.py](guard.py) checks the side equations
without inherited RS readings at ranks 44/44, 50/106 and 180/219. These
are generic ranks for arbitrary distinct query positions, using the
top homogeneous weight contribution described in [the main note](README.md).

For this calculation only, scale each lane coefficient j by z^j.
Scale its current public weight by z^(-j). The weight part of the two
sumcheck pairings is unchanged. This choice of weights is possible
since the preceding folds have one independent original mask coefficient
for each active address. For multilinear openings, scale each high-bit
odds ratio by z^(-2^i) at bit i of the lane index j, clearing the common
normalization. Low fold bits stay fixed. Apply this argument to one
stage at a time. Projected OOD readings entering that stage have free
suffix coordinates. Interpolation replaces each low coefficient k<t by
a linear combination of higher coefficients j with factors z^(j-k).
At formal zero this leaves exactly the low-zero matrix checked by the
program. No basis change or extra challenge is used in the protocol.

For a **single** surviving inherited reading, its first nonzero residual
degree is among t through t+h−1 by the completion calculation. Its lowest
power of z is a nonzero form supported just at that degree, generically
in the folds. The program checks that no such form lies in the intersection
of two side row spaces with identical folds and different OOD and weight
choices. This rank test persists for generic folds by nonvanishing of the
tested minors. Hence one of the choices extends the side rank by one.
This argument establishes nonvanishing, not a concrete total degree bound.

The six-reading result and the side calculation cannot be added together.
The remaining problem is transversality of all inherited forms to the
side equations, and movement of the resulting kernel at every hidden leaf.

## Testing the missing step

The joint probe in [guard.rs](guard.rs) keeps the original encoders. It
removes only the inherited readings with a complete small band open,
then tests rank at fixed exit with *all* remaining readings and side
equations together. It also performs the following response test.
The full image comparison retains every reading. Both tests passed on
the same 108 position tuples. These handpicked tuples give no estimate
of a failure probability.

In the first two blocks use the first fresh point of the first fold.
Its two observations are U+V and (1+r)U+rV. Replace the latter by V,
then replace U+V by a leading coefficient of a shortest lane (address
897 or 623). In a square invertible block the replacement preserves
rank exactly when the coefficient responds to changing U alone. With
fewer independent equations, it can also pass because the leader is
already free. In the last block check that the reserved coordinate
is free and the two high degrees of the shortest lanes have rank two
on a sampled kernel direction.

### Why this particular response matters

Work only with the top weight contribution, where the chosen fresh
point drops out of later public weights. Fix the downstream solution.
Write the multilinear evaluation in odds coordinates, dividing out
the common product of (1-p) for its bits. Vary the odds at bit 10 of
the lane degree in stage two, or bit 9 in stage one. The maximum
nonzero-lane lengths are 58 and 68 respectively. This bit is zero
on every variable of the fixed-exit system, including its lane-zero
correction. Only the forced lane-zero contribution from the exit
can have this bit set. It changes U alone. This fresh point retires
before stage exit and the downstream solution is independent of it.

If the exit has a nonzero coefficient with that bit set, the change
in U is a nonzero polynomial in the other odds. Distinct addresses
contribute distinct monomials. The last block has reserved coordinate
1584, with bit 10 set. A nonzero response thus gives a generically
nonzero leader at 623 in stage two, with bit 9 set. The same argument
then reaches 897 in stage one. Each leader gives a polynomial of
degree exactly t with t opened roots. This reduces the movement question
to local minors **provided** the joint ranks and responses hold generically.
For the unchanged basis the first block can be checked by the local
scaling argument. The other two still need a uniform argument.

### Separate encoder experiment

[response.py](response.py) also tests a smaller change than the
[three-stage proposal](README.md). Draw a fresh public field element z.
In the first two encoders only, add z times coefficient TAPS[j] to
coefficient j for j below t. This triangular change is invertible for
every z. It touches 1,504 coefficients across both commitments. The
transpose and old-domain folded readings would change too. The
terminal encoder stays untouched. No such change is installed.

On mask differences the taps exceed every nonzero lane's support in
the old stage. Only the inherited openings change. Their highest
z coefficient is the low evaluation matrix times the vector of taps.
Interpolation makes that matrix invertible for every distinct sample.
In the top weight part, taking the highest possible z degree in these
equations therefore gives individual coordinate constraints. Each
survives the local scaling above after removing its monomial factor.
The leader replacements do too. In the last block each high degree
scales uniformly across lanes, preserving the movement minor up to
a factor for the degrees and reserved coordinate.

The script verifies these limiting blocks at ranks 44, 106 and 219
(including the spare), both leader replacements and the final rank-two
minor. This is a proposed route to an offline certificate. It needs
review of the polynomial argument and degree budget, and correspondence
with the full protocol before it can replace a release check.

## Reproduction

Run the [image experiment](README.md#counting-an-obstruction) for the
rank comparisons and timing. From the repository root run the offline
checks with NumPy and the existing release library as follows.

```sh
python3 benchmarks/offline-privacy/guard.py
python3 benchmarks/offline-privacy/response.py
cargo build --locked --release --lib
rustc --edition 2024 -O -C lto=thin -C panic=abort -L dependency=target/release/deps \
  --extern epoch_joinsplit=target/release/libepoch_joinsplit.rlib \
  benchmarks/offline-privacy/gram.rs -o target/gram
target/gram
```
