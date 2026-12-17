module
public import Ironwood.Privacy.Inversion.Mask
import Mathlib.Tactic.Module

@[expose] public section
noncomputable section
namespace Ironwood.Privacy.Mask
open DriftLab Binary Ironwood.Commitment.Address
open scoped Classical
variable {F Ω : Type} [Field F] [AddCommGroup Ω] [Module F Ω] {m n k : ℕ}

variable (z : Profile)

abbrev Addresses (m n k : ℕ) :=
  {p : Bits n × Bits m // marked z k (flat p.1 p.2)}

def scatter : (Addresses z m n k → F) →ₗ[F] Table F m n where
  toFun w i j := if h : marked z k (flat i j) then w ⟨(i,j),h⟩ else 0
  map_add' := by intros; funext i j; split <;> simp_all
  map_smul' := by intros; funext i j; split <;> simp_all

def folded (r : F) (P : Ω →ₗ[F] Table F m (n+1)) : Ω →ₗ[F] Table F m n where
  toFun w := fold r (P w)
  map_add' := by intros; rw [map_add]; funext i; simp [fold,side]; module
  map_smul' := by intros; rw [map_smul]; funext i; simp [fold,side]; module

end Ironwood.Privacy.Mask
