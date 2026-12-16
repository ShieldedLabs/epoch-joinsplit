import Proofs.Compiler.LocalConstraints

namespace Ironwood.R1CS

/-- One affine root equation of the form 1 * (public bit XOR return bit) = 0,
or 1 * public bit = 0 for the top padding bit. -/
def equalityGate (body : ChipBody) (eqIdx pin : Nat) (other : Option Nat) : Bool :=
  let rhs := match other with | none => #[pin] | some q => #[pin,q]
  decide (eqIdx < 64*body.packets ∧ body.localA.pins eqIdx = #[0] ∧
    body.localB.pins eqIdx = rhs ∧ body.localC.pins eqIdx = #[])

theorem equalityGate_sound {body : ChipBody} {eqIdx pin : Nat} {other : Option Nat}
    (checked : equalityGate body eqIdx pin other)
    {pins : Nat → Bool} (sat : body.LocalHolds pins) (unit : pins 0 = true) :
    pins pin = (other.map pins).getD false := by
  obtain ⟨hl,ha,hb,hc⟩ := of_decide_eq_true checked
  have eqn := sat ⟨eqIdx,hl⟩
  change ((body.localA.pins eqIdx).foldl _ false && (body.localB.pins eqIdx).foldl _ false) =
    (body.localC.pins eqIdx).foldl _ false at eqn
  cases other <;> rw [ha,hb,hc] at eqn
  · change ((false ^^ pins 0) && (false ^^ pins pin)) = false at eqn
    simpa [unit] using eqn
  · rename_i q
    change ((false ^^ pins 0) && ((false ^^ pins pin) ^^ pins q)) = false at eqn
    simpa [unit] using eqn

end Ironwood.R1CS
