module
public import Ironwood.Privacy.Inversion.Mask
import Mathlib.Tactic.Module

/-! Public weights are drawn once. Their linear image after any prefix
of folds still covers every table supported on the remaining marks.
We can therefore count bad draws in the original sample space. -/
@[expose] public section
noncomputable section
namespace Ironwood.Privacy.Mask
open DriftLab Binary Ironwood.Commitment.Address
open scoped Classical
variable {F Ω : Type} [Field F] [AddCommGroup Ω] [Module F Ω] {m n k : ℕ}

/-- At entry take one independent field element per marked address. -/
abbrev Addresses (m n k : ℕ) :=
  {p : Bits n × Bits m // marked k (flat p.1 p.2)}

def scatter : (Addresses m n k → F) →ₗ[F] Table F m n where
  toFun w i j := if h : marked k (flat i j) then w ⟨(i,j),h⟩ else 0
  map_add' := by intros; funext i j; split <;> simp_all
  map_smul' := by intros; funext i j; split <;> simp_all

/-- Unmarked coordinates must remain zero when writing a new direction. -/
def Covers (k : ℕ) (P : Ω →ₗ[F] Table F m n) :=
  ∀ t : Table F m n, (∀ i j, ¬marked k (flat i j) → t i j = 0) → ∃ w, P w = t

theorem covers_scatter : Covers k (scatter (F := F) (m := m) (n := n) (k := k)) := by
  intro t ht
  refine ⟨fun a => t a.1.1 a.1.2,?_⟩
  funext i j
  by_cases h : marked k (flat i j)
  · simp [scatter,h]
  · simp [scatter,h,ht i j h]

theorem Covers.scale {P : Ω →ₗ[F] Table F m n} (h : Covers k P)
    {α : F} (nz : α ≠ 0) : Covers k (α • P) := by
  intro t ht
  obtain ⟨w,rfl⟩ := h t ht
  exact ⟨α⁻¹ • w,by rw [LinearMap.smul_apply,map_smul,smul_inv_smul₀ nz]⟩

def folded (r : F) (P : Ω →ₗ[F] Table F m (n+1)) : Ω →ₗ[F] Table F m n where
  toFun w := fold r (P w)
  map_add' := by intros; rw [map_add]; funext i; simp [fold,side]; module
  map_smul' := by intros; rw [map_smul]; funext i; simp [fold,side]; module

/-- Each marked child has its own marked even parent. Set just that
parent, using the same nonzero factor needed to recover lane zero. -/
theorem Covers.step {P : Ω →ₗ[F] Table F m (n+1)} (h : Covers (k+1) P)
    {r : F} (nz : 1-r ≠ 0) : Covers k (folded r P) := by
  intro t ht
  let u : Table F m (n+1) := fun i => if i 0 then 0 else (1-r)⁻¹ • t (Fin.tail i)
  have support : ∀ i j, ¬marked (k+1) (flat i j) → u i j = 0 := by
    intro i j
    rw [← Fin.cons_self_tail i,pair]
    cases i 0
    · simp only [Bool.false_eq_true,ite_false,add_zero,even_slot,not_or]
      intro outside
      simp [u,ht _ _ outside.2]
    · simp [u]
  obtain ⟨w,hw⟩ := h u support
  have left : side false u = (1-r)⁻¹ • t := by funext i; simp [side,u]
  have right : side true u = 0 := by funext i; simp [side,u]
  refine ⟨w,?_⟩
  change fold r (P w) = t
  rw [hw,fold,left,right,smul_inv_smul₀ nz,smul_zero,add_zero]

/-- Regrouping at a stage boundary preserves the address of every weight. -/
theorem Covers.link {P : Ω →ₗ[F] Table F (n+m) 0} (h : Covers k P) :
    Covers k ((Outer.Link.splitColumn F n m).toLinearMap.comp P) := by
  intro t ht
  let L := Outer.Link.splitColumn F n m
  obtain ⟨w,hw⟩ := h (L.symm t) (by
    intro i j hj
    rw [Subsingleton.elim i (Fin.elim0 : Bits 0)] at hj
    apply ht
    rw [← append,Fin.append_castAdd_natAdd]
    exact hj)
  exact ⟨w,show L (P w) = t by rw [hw,LinearEquiv.apply_symm_apply]⟩

end Ironwood.Privacy.Mask
