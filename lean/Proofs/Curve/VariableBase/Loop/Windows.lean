import Proofs.Curve.VariableBase.Windows
import Proofs.Curve.VariableBase.Split.Scalar

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourWindows
open Integer PackedAdder
open RecoveryJoinSplit.PallasGroup (G)
open RecoveryJoinSplit.PallasGroup.ScalarSplit (combine image coefficient fourWay)
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩

def sign (b : Bool) : Int := 2*(b.toNat:Int)-1

def entry (p n : G) (i : Fin 8) :=
  combine 1 (sign (i.val.testBit 2)) p + combine (sign (i.val.testBit 1)) (sign (i.val.testBit 0)) n

theorem selected (w : Nat → Bool) (one : w 0=true) (p n : G) :
    (if w 2 then entry p n (Digit.index w) else -(entry p n (Digit.index w))) =
      combine (sign (w 2)) (sign (w 1)) p + combine (sign (w 4)) (sign (w 3)) n := by
  cases a : w 1 <;> cases b : w 2 <;> cases c : w 3 <;> cases d : w 4 <;>
    norm_num [entry,Digit.index,PackedAdder.parity,one,a,b,c,d,sign,combine,Nat.testBit] <;> abel

def half (w : Nat → Bool) (pin j n : Nat) : Int :=
  2*(digits w (pin+j) n:Int)-((2:Int)^n-1)

theorem next (w : Nat → Bool) (pin j n : Nat) :
    half w pin j (n+1)=2*half w pin (j+1) n+sign (w (pin+j)) := by
  unfold half sign
  rw [Windows.digitsShift,Nat.add_assoc pin j 1,pow_succ]
  push_cast
  ring

def bitSum (p n : G) (w : Nat → Bool) (j : Nat) :=
  combine (sign (w (27599+j))) (sign (w (27665+j))) p+
    combine (sign (w (27731+j))) (sign (w (27797+j))) n

def partialSum (p n : G) (w : Nat → Bool) (i : Nat) :=
  let f := fun pin => half w pin (64-i) (i+1)
  combine (f 27599) (f 27665) p+combine (f 27731) (f 27797) n

theorem start (p n : G) (w : Nat → Bool) : partialSum p n w 0=bitSum p n w 64 := by
  simp [partialSum,half,bitSum,sign,digits]

theorem step (p n : G) (w : Nat → Bool) {i : Nat} (hi : i<64) :
    partialSum p n w (i+1)=partialSum p n w i + bitSum p n w (63-i) +partialSum p n w i := by
  have nextHalf (pin : Nat) :
      half w pin (64-(i+1)) (i+1+1) = 2*half w pin (64-i) (i+1)+sign (w (pin+(63-i))) := by
    rw [next,show 64-(i+1)=63-i by omega,show 63-i+1=64-i by omega]
  unfold partialSum bitSum
  simp only [nextHalf,combine,add_zsmul,mul_zsmul]
  abel

def correction (p n : G) (w : Nat → Bool) :=
  combine ((w 27664).toNat:Int) ((w 27730).toNat:Int) p+combine ((w 27796).toNat:Int) ((w 27862).toNat:Int) n

def signed (w : Nat → Bool) (pin : Nat) := half w pin 0 65-(w (pin+65)).toNat

/-- The point equality is the four-way GLV numerator/denominator relation. -/
private theorem imageNeg (q : G) : image (-q) = -(image q) := by rw [RecoveryJoinSplit.PallasGroup.ScalarSplit.image_eq,RecoveryJoinSplit.PallasGroup.ScalarSplit.image_eq,zsmul_neg]

theorem extracted (p q : G) (w : Nat → Bool)
    (checked : partialSum p (-q) w 64=correction p (-q) w) :
    combine (signed w 27599) (signed w 27665) p = combine (signed w 27731) (signed w 27797) q := by
  apply sub_eq_zero.mp
  calc
    _ = partialSum p (-q) w 64-correction p (-q) w := by
      unfold signed partialSum correction combine
      simp only [Nat.reduceSub,Nat.reduceAdd,sub_zsmul,zsmul_neg,imageNeg]
      abel
    _ = 0 := sub_eq_zero.mpr checked

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourWindows
