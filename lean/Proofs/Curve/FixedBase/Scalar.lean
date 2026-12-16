import Proofs.Curve.FixedBase.Windows
import Proofs.Curve.Addition.BatchPorts

namespace Ironwood.R1CS.Circuit.JoinSplit.FixedLookup
open ParameterCheck PositionalPorts PointFrame
open RecoveryJoinSplit RecoveryJoinSplit.PallasGroup
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
local instance : Fact baseModulus.Prime := ⟨Tangent.basePrime⟩

def prefixValue (width n k : Nat) := k % 2^(min 255 (width*n))

theorem prefix_succ {width j : Nat} (hw : width=4 ∨ width=8) (hj : j<count width) (k : Nat) :
    coefficient width j k + prefixValue width j k = prefixValue width (j+1) k := by
  have position : width*j ≤ 255 := by rcases hw with rfl|rfl <;> simp [count] at hj <;> omega
  have next : min 255 (width*(j+1)) = width*j+bits width j := by
    rw [Nat.mul_succ]; unfold bits; omega
  simp only [coefficient,prefixValue,next,min_eq_right position,pow_add,Nat.mod_mul]
  ac_rfl

theorem prefix_end {width} (hw : width=4 ∨ width=8) (w : Nat → Bool) :
    prefixValue width (count width) (scalar w) = scalar w := by
  have top : min 255 (width * count width) = 255 := by rcases hw with rfl|rfl <;> decide
  exact (congrArg (fun n => scalar w % 2^n) top).trans (Nat.mod_eq_of_lt (BitVec.isLt _))

noncomputable def entry (width j : Nat) (base : Fin 4) (w : Nat → Bool) :=
  forget ((coefficient width j (scalar w)) • generator base)

noncomputable def prefixPoint (width n : Nat) (base : Fin 4) (w : Nat → Bool) :=
  forget ((prefixValue width n (scalar w)) • generator base)

theorem entry_add {width j} (hw : width=4 ∨ width=8) (hj : j<count width) (base : Fin 4) (w : Nat → Bool) :
    (entry width j base w).add (prefixPoint width j base w) = prefixPoint width (j+1) base w := by
  rw [entry,prefixPoint,prefixPoint,← forget_add,← add_nsmul,prefix_succ hw hj]

theorem packedPointBound (p : Point) : pointWord p < 2^510 := by
  cases p with
  | identity => decide
  | affine x y =>
    change x.val+(y.val <<< 255) < 2^510
    have hx := x.isLt.trans (by decide : baseModulus < 2^255)
    have hy := y.isLt.trans (by decide : baseModulus < 2^255)
    rw [Nat.shiftLeft_eq]
    omega

theorem splitWordBit (lo hi width k : Nat) (bound : lo < 2^width) :
    (lo + (hi <<< width)).testBit k = if k < width then lo.testBit k else hi.testBit (k-width) := by
  rw [Nat.shiftLeft_eq,Nat.add_comm lo,Nat.mul_comm hi]
  exact Nat.testBit_two_pow_mul_add hi bound k

private theorem windowBit (p : Point) (k : Nat) :
    (windowWord p).testBit k = if k<510 then (pointWord p).testBit k
      else ((p.extract*p.extract).val.testBit (k-510)) :=
  splitWordBit (pointWord p) (p.extract*p.extract).val 510 k (packedPointBound p)

private theorem extractX (p : Point) : p.extract = (RecoveryJoinSplit.PointAddition.coordinates p).1 := by
  cases p <;> rfl

theorem entryPins {width j : Nat} {base : Fin 4} {w : Nat → Bool}
    (record : ∀ k : Fin (resultBits width j), w ((windowAt width j).output+k.val) =
      (windowWord (entry width j base w)).testBit k.val) :
    PointAt w (windowAt width j).output (entry width j base w) ∧
    (resultBits width j = 765 → SquareAt w ((windowAt width j).output+510) (entry width j base w)) := by
  constructor
  · intro k
    have lo : 510 ≤ resultBits width j := by unfold resultBits; split <;> decide
    simpa only [windowBit,ite_eq_left k.isLt,pointWordBit] using record ⟨k.val,k.isLt.trans_le lo⟩
  · intro wide k
    have bound : 510+k.val < resultBits width j := by rw [wide]; have := k.isLt; omega
    have val := record ⟨510+k.val,bound⟩
    dsimp only at val
    rw [windowBit,ite_eq_right (by omega),show 510+k.val-510 = k.val by omega,extractX] at val
    exact (Nat.add_assoc _ _ _ ▸ val)

theorem firstPoint {width : Nat} (hw : width=4 ∨ width=8) (base : Fin 4) (w : Nat → Bool) :
    entry width 0 base w = prefixPoint width 1 base w := by
  have h := entry_add hw (j := 0) (by rcases hw with rfl|rfl <;> decide) base w
  have zero : prefixPoint width 0 base w = Point.identity := by
    simp only [prefixPoint,prefixValue,Nat.mul_zero,Nat.min_zero,Nat.pow_zero,Nat.mod_one,zero_nsmul]
    rfl
  rw [zero] at h
  rw [← h]
  cases entry width 0 base w <;> rfl

end Ironwood.R1CS.Circuit.JoinSplit.FixedLookup
