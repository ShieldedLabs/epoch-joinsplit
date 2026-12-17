# Deterministic RS bijection check

The [sender](../../src/outer/rank.rs) checks the actual public
tape before releasing a proof. Fixing the mask at address 405,504 leaves
2,247 masks for 2,247 field coordinates. These are 1,845 opening fields,
280 OOD fields, 26 sumcheck fields and 96 terminal fields. The mask
announcement is determined by the pairing updates. Merkle digests are
outside the affine map.

* Terminal reconstruction checks 32 projections and the 96 tail fields.
* Interpolation handles 840, 570 and 341 opening coordinates. Each
  previous query is evaluated once in its original basis.
* The remaining matrices must be square and have full rank 44, 106 and
  218 respectively. A singular matrix with a consistent solution fails.
* Solving backwards with the spare coordinate set to one gives the
  direction preserving the field view. Check that it moves every
  unopened leaf, using a degree certificate or an exact scan when needed.

Any failed check withholds the proof. No randomized rank trial is needed.

## Why placement is a separate obligation

The [joint theorem](../../verification/Privacy/RSJoint.lean) works for
**any layout**. Fix the public tape and let $y$ be the inner messages
sent with seed $p$. Whenever the outer test can run, the unmasked
word $t(p)$ must satisfy the public bridge equation $C_y(t(p))=b_y$.
Recovery proves this from the satisfying assignment and checked placement.
Another sender can establish the same equation directly.

The check concerns differences **within** that equation. For example,
take $C(x,y,z)=x$, view $V(x,y,z)=(x,y)$ and masks $S(r,s)=(0,r,s)$.
Every difference in the kernel can be masked. The second mask can even
move a hidden leaf containing $z$ without changing the view. Yet a sender
that writes a secret into $x$ reveals it. The check never inspects $x$.
Aborting on a failed equation can itself leak information if failure
depends on the witness.

## Lean review

Start at [AuditRSM2.lean](../../verification/AuditRSM2.lean).
[PublicTape.uniqueFields](../../verification/Privacy/RSJoint.lean)
combines the inner pad and helper permutation with the outer bijection.
On an accepted tape with nonzero helper challenge, each inner message,
independent field vector and fixed spare value has exactly one preimage.
The 1,845 opening fields consist of 56 and 38 groups of 16 (the folded
evaluation and 15 lanes) and 11 groups of 31 lanes.

[Plan.Check](../../verification/Privacy/Bijection.lean) spells out the
deterministic release predicate on public linear maps. Rust correspondence
requires checking three facts.

1. The reduced elimination has trivial kernel when the spare is zero.
   The last pivot chosen during back substitution is a folded coefficient.
   The final nonzero check at the original spare address lets us normalize
   the resulting direction at that address.
2. A difference preserving the bridge claim and independent fields
   vanishes on the full view. Review lane-zero recovery, terminal
   reconstruction and the pairing update for the mask announcement.
3. The normalized direction moves every unopened leaf. The test-only
   full replay below checks the direction on the fixture.

[RSM2.privacy](../../verification/Privacy/RSEndToEnd.lean) bounds
advantage including rejection by $(a+b)/2^{128}$ for at most $a$ prior
and $b$ subsequent fresh leaf queries. The challenge tape and indexed
leaf oracle are ideal. Any public deterministic parent hash works. The
simulator samples 1,441,687 hidden digests and computes 1,441,789 parent
hashes across the three trees. This cost belongs to simulation alone.
Lean does not verify the Rust checker or bound honest rejection.

The [typed knowledge theorem](rs-knowledge.md) uses the same mask
addresses. Its hash assumptions are separate.

## Why one spare suffices

Condition on the public tape and field view. Each hidden leaf tuple
has the form $A_i + c B_i$ with $B_i$ nonzero and the same uniform
field element $c$ for every position. The [leaf input](../../src/commitment/merkle/blake3.rs)
includes the stage and position. Each guess therefore targets one tuple
and can match at most one value of $c$. The simulator uses the oracle
on opened leaves, samples digests for the others and hashes upward to
obtain both the roots and the authentication paths.

## Reproduction

After `./check prepare`, run `./check rs-placement` to compare the
exported allocation with Lean and `./check rs-privacy` to audit the
theorem and replay the direction against the sender's original
equations and all three trees on the fixture.
