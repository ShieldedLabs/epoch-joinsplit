import Review.PathMean

/-! Integrate over all public histories. A failed trial remains
visible in the log. An exhausted search contributes no release. -/
noncomputable section
namespace Review.Prefix
open DriftLab Ironwood Boundary OuterProof Fields Finset Privacy.RS Composition
open Privacy.RS.Concrete (scatter)
open FiatShamir.Blake3 (Digest)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000
attribute [local irreducible] full Finset.expect Batching.nonces released SearchTape.draw

variable {ε : ℝ}

private theorem search {I A : Type} [Fintype A] [Nonempty A] {n : ℕ} [NeZero n]
    (pos : 0 ≤ ε) (ids : List I) (f g : SearchTape I n A → ℝ)
    (ok : ∀ t, |f t - g t| ≤ ε) :
    |SearchTape.draw ids f (fun _ => 0) - SearchTape.draw ids g (fun _ => 0)| ≤ ε := by
  induction ids generalizing f g with
  | nil => simpa only [SearchTape.draw,sub_zero,abs_zero] using pos
  | cons i ids ih =>
    rw [SearchTape.draw,SearchTape.draw]
    apply uniform
    intro b
    split
    · apply ok
    apply uniform
    intro y
    exact ih _ _ fun _ => ok _

private theorem release {Q A : Type} {O : Q → Type} [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]
    (pos : 0 ≤ ε) (p : Check O A) (f g : Log O → A → ℝ)
    (ok : ∀ l a, |f l a - g l a| ≤ ε) : |released p f - released p g| ≤ ε := by
  unfold released
  induction p.run generalizing f g with
  | done y =>
    rw [logged,logged]
    cases y
    · simpa using pos
    · apply ok
  | query i next ih =>
    rw [logged,logged]
    apply uniform
    intro y
    exact ih y _ _ fun _ _ => ok _ _

variable (I : Circuit)

def sample (pay : Path → Batching.Tape → ℝ) :=
  𝔼 y : Privacy.Bridge.Seeds, released (InnerSender.simulate I y.1) fun l r =>
    𝔼 u : F, if u ≠ 0 then 𝔼 ad : Batching.Pair,
      SearchTape.draw Batching.nonces (pay ⟨y,l,r.1,r.2,u,ad⟩) (fun _ => 0)
    else 0

theorem sampleBound (pos : 0 ≤ ε) (f g : Path → Batching.Tape → ℝ)
    (ok : ∀ s, s.u ≠ 0 → ∀ t, |f s t - g s t| ≤ ε) :
    |sample I f - sample I g| ≤ ε := by
  unfold sample
  apply uniform
  intro y
  apply release pos
  intro l r
  apply uniform
  intro u
  split
  · rename_i nz
    apply uniform
    intro ad
    exact search pos _ _ _ (ok _ nz)
  · simpa using pos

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
