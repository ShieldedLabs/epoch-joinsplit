import Review.Simulation.PathMean

/-! Integrate over all public histories. A failed trial remains
visible in the log. An exhausted search contributes no release. -/
noncomputable section
namespace Review.Prefix
open Drift Ironwood Boundary OuterProof Fields Finset Privacy.RS Composition
open Privacy.RS.Concrete (scatter)
open FiatShamir.Blake3 (Digest)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000
attribute [local irreducible] full Finset.expect Batching.nonces released SearchTape.draw

/-- Search failure contributes zero. A relation on two scores that holds at
zero and survives averaging therefore passes through both searches. -/
structure ClosedUnderMean (R : ℝ → ℝ → Prop) : Prop where
  zero : R 0 0
  mean : ∀ {A : Type} [Fintype A] [Nonempty A] {f g : A → ℝ},
    (∀ a, R (f a) (g a)) → R (𝔼 a, f a) (𝔼 a, g a)

variable {R : ℝ → ℝ → Prop} (closed : ClosedUnderMean R)
include closed in
theorem ClosedUnderMean.search {I A : Type} [Fintype A] [Nonempty A] {n : ℕ} [NeZero n]
    (ids : List I) (f g : SearchTape I n A → ℝ) (ok : ∀ t, R (f t) (g t)) :
    R (SearchTape.draw ids f (fun _ => 0)) (SearchTape.draw ids g (fun _ => 0)) := by
  induction ids generalizing f g with
  | nil => rw [SearchTape.draw,SearchTape.draw]; exact closed.zero
  | cons i ids ih =>
    rw [SearchTape.draw,SearchTape.draw]
    apply closed.mean; intro b
    split
    · apply ok
    exact closed.mean fun _ => ih _ _ (fun _ => ok _)

include closed in
private theorem release {Q A : Type} {O : Q → Type} [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]
    (p : Check O A) (f g : Log O → A → ℝ)
    (ok : ∀ l a, R (f l a) (g l a)) : R (released p f) (released p g) := by
  unfold released
  induction p.run generalizing f g with
  | done y =>
    rw [logged,logged]
    cases y
    · exact closed.zero
    · apply ok
  | query i next ih =>
    rw [logged,logged]
    exact closed.mean fun y => ih y _ _ (fun _ _ => ok _ _)

variable (I : Circuit)

def sample (pay : Path → Batching.Tape → ℝ) :=
  𝔼 y : Privacy.Bridge.Seeds, released (InnerSender.simulate I y.1) fun l r =>
    𝔼 u : F, if u ≠ 0 then 𝔼 ad : Batching.Pair,
      SearchTape.draw Batching.nonces (pay ⟨y,l,r.1,r.2,u,ad⟩) (fun _ => 0)
    else 0

include closed in
theorem ClosedUnderMean.sampleRel (f g : Path → Batching.Tape → ℝ)
    (ok : ∀ s, s.u ≠ 0 → ∀ t, R (f s t) (g s t)) : R (sample I f) (sample I g) := by
  unfold sample
  apply closed.mean; intro y
  apply release closed; intro l r
  apply closed.mean; intro u
  split
  · rename_i nz
    apply closed.mean; intro ad
    exact closed.search _ _ _ (ok _ nz)
  · exact closed.zero

theorem sampleBound {ε : ℝ} (pos : 0 ≤ ε) (f g : Path → Batching.Tape → ℝ)
    (ok : ∀ s, s.u ≠ 0 → ∀ t, |f s t - g s t| ≤ ε) :
    |sample I f - sample I g| ≤ ε := by
  have law : ClosedUnderMean (fun x y => |x - y| ≤ ε) :=
    ⟨by simpa using pos,fun h => uniform h⟩
  exact law.sampleRel I f g ok

variable (x : Security.Public) (id : Digest) (h : Online.Log) (p : Placement.Checked)
    {n : ℕ} (w : R1CS.Witness n) (after : Follow)

theorem draw :
    (𝔼 m, coupled I m (p.rsBits w) fun r =>
      outer x id h I p.layout (p.rsWord w r + scatter m)
        (fun l proof => yes l (after id (some proof)))) =
    sample I fun s t => 𝔼 v, 𝔼 α, masked x id h I p.layout (s.word I p w) s t after v α := by
  rw [maskLast I p w (fun word => outer x id h I p.layout word
    (fun l proof => yes l (after id (some proof))))]
  unfold paths Batching.samples sample
  apply expect_congr rfl
  intro y _
  apply InnerSender.releaseEq
  intro l r
  apply expect_congr rfl
  intro u _
  split
  · apply expect_congr rfl
    intro ad _
    simp only [SearchTape.average]
    apply expect_congr rfl
    intro v _
    apply expect_congr rfl
    intro α _
    apply SearchTape.congr
    intro t _
    exact accepted _ _ _ _ _ _ _ _ _ _ _
  · rfl

end Review.Prefix
