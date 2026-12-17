# RSM2 privacy

[The joint Lean theorem](../../verification/Privacy/RSEndToEnd.lean)
starts from a certified Recovery circuit, a checked placement covering that
circuit, and a satisfying assignment. It bounds the difference between the
real and simulated observer's acceptance probabilities by
$(1+a+b)/2^{128}$, where $a$ bounds prior oracle queries and $b$ bounds
subsequent queries. Both experiments include public rejection. The bound
is unconditional over the experiment, including aborts.

The model fixes a public challenge tape and uses ideal Merkle oracles.
The observer can retain that tape. Outer choices can depend on the inner
ciphertext and responses. The inner pad and helper permutation lets the
simulator sample those messages uniformly. It then solves one public
linear equation for a dummy word and uses fresh masks. No witness or
transfer enters the simulated experiment.

Run `./check prepare` once for the circuit, then `./check rs-privacy`.
The latter runs the Rust rank and mask tests, exercises the full trial
on the Recovery vector, and [audits the Lean dependencies](../../verification/AuditRSM2.lean)
in the same RS project as extraction. Use `./check rs-placement` to check
the exported placement against the circuit.

## Does the rank trial check placement?

The [joint theorem](../../verification/Privacy/RSJoint.lean) works for
**any layout**. Fix the public tape and let $y$ be the inner messages
sent with seed $p$. Whenever the outer test can run, the unmasked
word $t(p)$ must satisfy the public bridge equation $C_y(t(p))=b_y$.
Recovery proves this from the satisfying assignment and checked placement.
Another sender can establish the same equation directly.

The trial checks differences **within** that equation. For example,
take $C(x,y,z)=x$, view $V(x,y,z)=(x,y)$ and masks $S(r,s)=(0,r,s)$.
Every difference in the kernel can be masked. The second mask can even
move a hidden leaf containing $z$ without changing the view. Yet a sender
that writes a secret into $x$ reveals it. The trial never inspects $x$.
Aborting on a failed equation can itself leak information if failure
depends on the witness.

## What the test checks

Fix the public tape. Write $C$ for the linear part of the bridge equation,
$S$ for scattering 3,597 mask values into the committed word and $V$ for
the [joint field view](../../verification/Privacy/RSView.lean). This view
includes the mask announcement, every opened lane of the three RS codes,
entry answers, slopes, fresh endpoints, both sumcheck coefficients in
each of 13 folds and all 128 terminal values. Some of these fields are
redundant. Privacy requires two properties.

1. $V(\ker C) \subseteq \mathrm{im}(VS)$. For any two solutions, a
   translation of the mask vector makes the entire field view identical.
2. There is a mask direction $u$ with $VSu=0$ whose encoding changes
   every unopened leaf in all three trees. A fresh uniform multiple of
   this direction leaves the mask distribution unchanged and limits
   a guess of any fixed hidden leaf to one chance in the field size.

[Lean proves](../../verification/Privacy/RS.lean) that these suffice for
the joint ideal-tree experiment. The bijection is on mask draws. The
redundant field messages need not be independent uniform samples.

## One randomized trial

With `--features rs-privacy-trial` the RSM2 prover also runs the
[full trial](../../src/outer/rank/replay.rs) before returning bytes. The
verifier and wire stay the same. This path retains the running coefficients,
draws 16 MiB of fresh randomness, and scans all 1,441,792 leaf positions
twice. The default build uses only the cheaper reduced check below.

After freezing the tape, sample $d$ uniformly in $\ker C$ by correcting
one pivot of a uniform word, or keep the whole word if $C=0$. An untrusted
solver proposes masks $r,u$. Replay the sender forwards on $d+Sr$ and
$Su$. Check the support of both corrections, zero field views and motion
of every hidden leaf for $Su$. The plus sign uses characteristic two.
Any failed check withholds the proof.

[The false-accept lemma](../../verification/Privacy/RSTrial.lean) allows
any solver, even one chosen to exploit the sampled displacement. If the
first property fails, the displacements admitting a correction form a
proper subspace. Its density is at most $2^{-128}$. If the second fails,
no proposed direction can pass. On a good tape the ordinary privacy
bound applies, and on a bad tape the probability of release alone bounds
the distinguishing advantage. Taking the larger bound gives the stated
result for every tape before averaging. A passing offline trial on one
fixture gives no guarantee for different tapes. The theorem for this
route uses a fresh trial on each proof.

## Why these matrices

This is the white-box argument for the [checker](../../src/outer/rank.rs).
Lean uses [one block solve](../../verification/Privacy/RSBlocks.lean)
both to match the visible coordinates and to move hidden leaves. The
[reduction certificate](../../verification/Privacy/RSReduction.lean)
uses the full plan's mask map, encoders and opened sets directly.
The certificate gives a linear lift from pivot, free and reserved
coordinates to masks. Lean derives the residual matrix from this lift,
proves its entry formula and uses row independence to solve the block.
The blocks may have different sizes. No permutation of a separate
2,247-element array needs to be certified.

The remaining argument uses differences only. If two reduced views
agree, every visible sumcheck coefficient and retired evaluation cancels.
Each fold then multiplies the pairing difference by a nonzero scalar.
Its final value is zero because the terminal columns agree. Lean infers
that the initial pairing difference, and hence the mask announcement
difference, is zero too. With this certificate, `PublicTape.publish_reduced`
eliminates the full check from both experiments on a successful tape.

A reviewer still has to relate the Rust indices, lifts, pivots, reserved
lane and elimination result to these hypotheses, and verify the local
pairing and field identities. The randomized route checks proposed
solutions directly.

* Write a pair as $E=W'+rD$, $O=W'+(1+r)D$, where the successor $W'$
  is fixed and $D=E+O$. Starting with all 128 terminal coordinates,
  lift the folds backwards. A marked even child alone suffices to lift
  a successor when $r≠1$. Two marked children allow a free slope. The
  layout test checks the 13 slope prefixes and the terminal addresses.
* Within a stage, folding commutes with each lane's linear encoding.
  A leaf can be read as its successive slope tuples and one exit value.
  The direct slope observations have $15·56+15·38+31·11=1751$ coordinates.
  The first two exits contribute 94 further equations on successor words.
  The last exit follows from the terminal word.
* The preceding basis evaluates a pair as $E+xO$. With the successor
  fixed its slope multiplier is $r+x(1+r)$. An individual query with zero
  multiplier is rejected. Two sibling queries give the slope and the
  successor evaluation on the remaining coordinates by subtraction.
  Carry that evaluation one fold. Reject unconsumed carries at stage end.
  This uses the actual old basis coordinates throughout.
* An anchor gives one slope per fold and one final projected value.
  A fresh pair gives the slope and one projected value. A projected
  value at $(a,p)$ on the next word has multiplier $a+r$ on the next
  slope evaluated at $p$. Reject zero multipliers. The 32 terminal
  projections are already covered by the terminal word. The OOD count
  is $(2+2)·5+27·6+2(16+16+17)-32=248$.
* For each round the two sent sumcheck coefficients on free slopes
  have weights $r q_{even}$ and $q_{even}+q_{odd}$. For nonzero $r$
  these span the two checked vectors. The folded target and these two
  coefficients determine the previous target since the missing linear
  coefficient has multiplier $r$. Undo public mixtures backwards.
  The original claim and nonzero batching scalar then determine the
  mask announcement. This uses validity of the bridge claim.
* Thus $128+1751+94+248+26=2247$. A permutation of all 3,597 draws
  couples two offsets. The map onto the reduced view has 1,350 spare
  dimensions. It is not bijective.

At each fold reduce the opening evaluation matrix to $[I|H]$.
The first coefficients solve arbitrary openings. Restrict each remaining
equation to the kernel by substituting $H$ for those coefficients.
Full rank solves the residual equations, including any incoming carries.
At stage entry exclude the high coefficients of one slope lane from
the solve. With the successor fixed to zero that lane can then equal
the polynomial vanishing precisely on the opened positions, since
the additive basis spans the required degrees. It moves each other
leaf. Lift to earlier stages with all observations zero. At each stage, choose a scalar that avoids
cancellation at every hidden position in that stage. Each position
excludes at most one scalar and there are fewer positions than field
elements. Later lifts preserve the stages already handled.

## Scope

The [knowledge theorem](rs-knowledge.md) uses typed trials and a random
Merkle compression function and requires no privacy rank hypothesis. The privacy proof
does not justify replacing the independent challenges with a seeded
Fiat–Shamir transcript, instantiating the ideal trees with BLAKE3, or
identifying Rust execution with Lean. It does not bound honest aborts.
In particular, the single-trial error is a false-accept bound, not an
estimate of how often a valid proof will be withheld.
