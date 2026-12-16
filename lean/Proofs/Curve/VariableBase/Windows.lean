import Proofs.Curve.VariableBase.Split.Babai
import Proofs.Curve.VariableBase.Digit

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Windows
open Integer Digit BabaiSplit
open RecoveryJoinSplit.PallasGroup (G)
open RecoveryJoinSplit.PallasGroup.ScalarSplit
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
theorem digitsShift (w : Nat → Bool) (pin n : Nat) :
    digits w pin (n+1)=(w pin).toNat+2*digits w (pin+1) n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    rw [digits,ih,show digits w (pin+1) (n+1)=digits w (pin+1) n+2^n*(w (pin+1+n)).toNat from rfl]
    rw [show pin+(n+1)=pin+1+n by omega,Nat.pow_succ]
    ring


end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Windows
