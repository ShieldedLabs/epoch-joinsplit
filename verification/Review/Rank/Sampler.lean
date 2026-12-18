import Review.Observation
import Review.Rank.Session

noncomputable section
namespace Review.Prefix.Rank
open Drift Ironwood Boundary Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500

variable {h : Online.Log} (d : Digest)

def Sampler.published (s : Sampler Reference.Proof h) (after : Follow) :=
  𝔼 i, (s.draw i).elim 0 fun (p,l) => yes l.val (after d (some p))

theorem Sampler.total (s : Sampler Reference.Proof h) (after : Follow) :
    s.run d after = s.published d after +
      (1 - s.published d (fun _ _ => .done true)) * yes h (after d none) := by
  unfold run published
  rw [← Fintype.expect_const (ι := s.Coins) (1:ℝ),← expect_sub_distrib,expect_mul,← expect_add_distrib]
  apply expect_congr rfl
  intro i _
  cases s.draw i with
  | none => simp
  | some a => rcases a with ⟨p,l⟩; simp [yes,Algo.expect]

def Sampled (h : Online.Log) (f : Follow → ℝ) :=
  ∃ s : Sampler Reference.Proof h, ∀ a, f a = s.published d a

variable {d}

theorem Sampled.zero : Sampled d h (fun _ => 0) := by
  refine ⟨{ Coins := Unit, draw := fun _ => none },fun a => ?_⟩
  simp [Sampler.published]

theorem Sampled.proof (p : Reference.Proof) (l : Online.Log) (ok : Preserves h l) :
    Sampled d h (fun a => yes l (a d (some p))) := by
  refine ⟨{ Coins := Unit, draw := fun _ => some (p,⟨l,ok⟩) },fun a => ?_⟩
  simp [Sampler.published]

theorem Sampled.mean {I : Type} [Fintype I] [Nonempty I] {f : Follow → I → ℝ}
    (ok : ∀ i, Sampled d h (fun a => f a i)) : Sampled d h (fun a => 𝔼 i, f a i) := by
  choose s eq using ok
  let mix : Sampler Reference.Proof h := {
    Coins := I × (∀ i, (s i).Coins)
    draw := fun (i,u) => (s i).draw (u i) }
  refine ⟨mix,fun a => ?_⟩
  simp only [eq,Sampler.published,mix]
  rw [← univ_product_univ,expect_product]
  apply expect_congr rfl
  intro i _
  exact (Fields.Tests.Bound.marginal (D := fun j => (s j).Coins) i
    (fun u => ((s i).draw u).elim 0 fun (p,l) => yes l.val (a d (some p)))).symm

end Review.Prefix.Rank
