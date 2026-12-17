# Deterministic RS bijection check

Enable `rs-bijective` and use `RecoveryCircuit::compile_bijective` on
both sides. This experimental profile has its own transcript domain.
Use `RecoveryKey::domain_seed()` for that domain. The default constructor
and `domain_from_setup` still select standard RSM2.

The [sender](../../src/outer/rank/bijective.rs) checks the actual public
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

## Lean review

Start at [AuditRSM2.lean](../../verification/AuditRSM2.lean).
[PublicTape.uniqueFields](../../verification/Privacy/RSEndToEnd.lean)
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

[RSM2.tightPrivacy](../../verification/Privacy/RSEndToEnd.lean) bounds
advantage including rejection by $(a+b)/2^{128}$ for at most $a$ prior
and $b$ subsequent fresh leaf queries. The challenge tape and indexed
leaf oracle are ideal. Any public deterministic parent hash works. The
simulator samples 1,441,687 hidden digests and computes 1,441,789 parent
hashes across the three trees. This cost belongs to simulation alone.
Lean does not verify the Rust checker or bound honest rejection. The
[typed knowledge theorem](rs-knowledge.md) selects standard RSM2.

## Reproduction

After `./check prepare`, run the fixture with both features to additionally
replay the direction against the original equations and all three trees
in the unit test.

```sh
cargo test --release --locked --features rs-bijective --lib outer::rank
cargo test --release --locked --features rs-bijective,rs-privacy-trial \
    --lib recovery_bijective -- --ignored --nocapture
```
