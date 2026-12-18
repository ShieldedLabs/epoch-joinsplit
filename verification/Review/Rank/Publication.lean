import Review.Rank.SamplingProof

/-! For any starting history, the simulated probability of a positive
response on publication lies between zero and the publication probability.
Both use exactly the same search failures and rank check. -/
noncomputable section
namespace Review.Prefix.Rank
open Drift Ironwood Boundary Outer Binary Folding OuterProof Fields Finset Privacy.RS
open Privacy.RS.Concrete Commitment
open FiatShamir.Blake3 (Digest Answer)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 950000
attribute [local irreducible] full Finset.expect Batching.nonces released SearchTape.draw

private theorem unit {I : Type} [Fintype I] [Nonempty I] {f : I → ℝ}
    (ok : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) : (𝔼 i, f i) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨expect_nonneg fun i _ => (ok i).1,expect_le univ_nonempty fun i _ => (ok i).2⟩

variable (x : Security.Public) (p : Placement.Checked) (after : Follow)
  {C : R1CS.ChipCircuit} (dims : Dimensions C) (h : Online.Log) (parent : Privacy.Trees.Parent)

def sampler (d : Digest) := (Sampled.publication x p d dims h parent).choose

theorem sampled (d : Digest) : published x p d after dims h parent =
    (sampler x p dims h parent d).published d after :=
  (Sampled.publication x p d dims h parent).choose_spec after

theorem simulate_eq : simulate x p after dims h parent =
    𝔼 d, (sampler x p dims h parent d).run d after := by
  simp only [simulate,mass,sampled,Sampler.total]

theorem probability (d : Digest) : mass x p d dims h parent ∈ Set.Icc (0:ℝ) 1 := by
  rw [mass,sampled]
  unfold Sampler.published
  apply unit; intro i
  cases (sampler x p dims h parent d).draw i with
  | none => simp
  | some a => rcases a with ⟨p,l⟩; simp [yes,Algo.expect]

theorem normalized : simulate x p after dims h parent ∈ Set.Icc (0:ℝ) 1 := by
  rw [simulate_eq]
  apply unit; intro d
  unfold Sampler.run
  apply unit; intro i
  have bounds (l : Online.Log) (out : Option Reference.Proof) :
      yes l (after d out) ∈ Set.Icc (0:ℝ) 1 :=
    (boundedDraws _ _ _ (by intro _ b; cases b <;> simp)).1
  split <;> apply bounds

end Review.Prefix.Rank
