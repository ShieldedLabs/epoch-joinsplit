module
public import Ironwood.Outer.Profile

/-! Triangular RS basis automorphism at stages with a successor. Each low
coefficient adds z times a fixed higher odd coefficient, leaving the RS
codeword space, list bounds and inter-stage sumcheck tensor structure intact. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer.Shear
open Drift Binary Folding Inner
open scoped Classical

structure Taps (s : Schedule) where
  atQuery : Fin s.queries → Fin (2^s.shape.m)
  above : ∀ j, s.queries ≤ (atQuery j).val

variable {s : Schedule} {F : Type} [Field F]

/-- The correction has support in the low prefix. -/
def correction (t : Taps s) (v : s.Column F) : s.Column F :=
  fun b =>
    if h : (Drift.Coding.index s.shape.m b).val < s.queries then
      v ((Drift.Coding.index s.shape.m).symm (t.atQuery ⟨_, h⟩))
    else 0

def shear (t : Taps s) (z : F) (v : s.Column F) : s.Column F :=
  v + z • correction t v

theorem shear_high (t : Taps s) (z : F) (v : s.Column F) (b : Bits s.shape.m)
    (hi : s.queries ≤ (Drift.Coding.index s.shape.m b).val) :
    shear t z v b = v b := by
  simp [shear, correction, not_lt.mpr hi]

theorem undo (t : Taps s) (z : F) (v : s.Column F) :
    shear t (-z) (shear t z v) = v := by
  have same : correction t (shear t z v) = correction t v := by
    funext b
    unfold correction
    split
    · exact shear_high t z v _ (by rw [Equiv.apply_symm_apply]; apply t.above)
    · rfl
  rw [shear, same, shear, neg_smul, add_neg_cancel_right]

theorem shear_zero (t : Taps s) (z : F) : shear t z (0 : s.Column F) = 0 := by
  funext b; simp [shear, correction]

def changeBasis (t : Taps s) (z : F) : s.Column F ≃ₗ[F] s.Column F where
  toFun := shear t z
  invFun := shear t (-z)
  left_inv := undo t z
  right_inv v := by simpa using undo t (-z) v
  map_add' x y := by
    funext b; simp only [shear, correction, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; split <;> ring
  map_smul' a x := by
    funext b; simp only [shear, correction, Pi.add_apply, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; split <;> ring

def code (t : Taps s) (z : F) (base : RS.Code s F) : RS.Code s F :=
  ⟨base.points, (changeBasis t z).trans base.basis⟩

theorem code_zero (t : Taps s) (base : RS.Code s F) : code t (0 : F) base = base := by
  cases base
  simp only [code, RS.Code.mk.injEq, true_and]
  ext v
  have eq : shear t (0 : F) v = v := by funext b; simp [shear]
  simp [changeBasis, eq]

@[simp] theorem encode_apply (t : Taps s) (z : F) (base : RS.Code s F) (v : s.Column F) :
    (code t z base).encode v = base.encode (shear t z v) := by
  funext i; rfl

theorem restore_apply (t : Taps s) (z : F) (base : RS.Code s F) (p : Polynomial F) :
    (code t z base).restore p = shear t (-z) (base.restore p) := by
  unfold RS.Code.restore code
  split
  · rfl
  · exact (shear_zero t (-z)).symm

theorem read_apply (t : Taps s) (z : F) (base : RS.Code s F)
    (S : Finset s.Position) (w : s.Position → F) :
    (code t z base).read S w = shear t (-z) (base.read S w) := by
  unfold RS.Code.read Drift.Coding.Decode.column
  exact restore_apply t z base _

theorem involutive (t : Taps s) (z : GF128) (v : s.Column GF128) :
    shear t z (shear t z v) = v := by
  simpa only [CharTwo.neg_eq] using undo t z v

theorem read_gf128 (t : Taps s) (z : GF128) (base : RS.Code s GF128)
    (S : Finset s.Position) (w : s.Position → GF128) :
    (code t z base).read S w = shear t z (base.read S w) := by
  simpa only [CharTwo.neg_eq] using read_apply t z base S w

end Ironwood.Outer.Shear
