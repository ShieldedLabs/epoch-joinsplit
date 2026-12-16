import Proofs.Curve.Addition.Domain
import Proofs.Hash.Sinsemilla.Positional.Hash
import Proofs.Curve.Order

namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts
open ParameterCheck Function
open RecoveryJoinSplit (Point)
open RecoveryJoinSplit.PallasGroup
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
attribute [local irreducible] RecoveryJoinSplit.Orchard.parameters
set_option maxRecDepth 8192

namespace Domain
private theorem finiteCurve {p : Point} (h : RecoveryJoinSplit.Orchard.finiteCurvePoint p) : p.onCurve ∧ p≠.identity := by
  cases p with
  | identity => contradiction
  | affine x y => exact ⟨h.2,by intro eqn;cases eqn⟩

noncomputable def generator (d : Fin 1024) : G := lift _ (finiteCurve (RecoveryJoinSplit.Orchard.sinsemillaOnCurve d)).1

theorem genFinite (d : Fin 1024) : generator d≠0 := by
  intro zero
  have fin := (finiteCurve (RecoveryJoinSplit.Orchard.sinsemillaOnCurve d)).2
  apply fin
  rw [←forget_lift _ (finiteCurve (RecoveryJoinSplit.Orchard.sinsemillaOnCurve d)).1]
  change forget (generator d)=_
  rw [zero];rfl

private theorem initialCurve (m : Message) : m.initial.onCurve := by
  unfold Message.initial
  split
  · exact (finiteCurve RecoveryJoinSplit.Orchard.fixedBasesOnCurve.2.2.2.2.1).1
  · exact (finiteCurve RecoveryJoinSplit.Orchard.fixedBasesOnCurve.2.2.2.2.2).1

noncomputable def domain (m : Message) : G := lift m.initial (initialCurve m)
noncomputable def term (m : Message) (w : Nat → Bool) (i : Nat) :=
  (2^(m.count-1-i) : Nat) • generator (m.digit w i)

/-- The independently defined positional prefix contains only the generator
entries. The coefficient of the domain point is always the nonzero 2^count. -/
noncomputable def prefixSum (m : Message) (w : Nat → Bool) : Nat → G
  | 0 => 0
  | i+1 => prefixSum m w i+term m w i
noncomputable def before (m : Message) (w : Nat → Bool) (i : Nat) :=
  (2^m.count : Nat) • domain m + prefixSum m w i

theorem termPoint (m : Message) (w : Nat → Bool) (i : Nat) :
    forget (term m w i) = entryPoint (m.count-1-i) (m.digit w i) := by
  rw [term,←doubleIterate]
  simp only [generator,forget_lift,entryPoint]

theorem termFinite (m : Message) (w : Nat → Bool) (i : Nat) : forget (term m w i) ≠ .identity := by
  have lt : 2^(m.count-1-i) < RecoveryJoinSplit.scalarModulus := by
    apply lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0<2) (j:=108) ?_) (by decide)
    cases m <;> simp [Message.count]
    omega
  have nz : term m w i≠0 := by
    intro eqn
    change (2^(m.count-1-i) : Nat) • generator (m.digit w i)=0 at eqn
    rw [←zero_nsmul (generator (m.digit w i))] at eqn
    have modEq := nsmul_inj_mod.mp eqn
    rw [order_of_nonzero _ (genFinite _),Nat.mod_eq_of_lt lt,Nat.zero_mod] at modEq
    exact (pow_ne_zero _ (by decide : 2≠(0:Nat))) modEq
  cases h : term m w i with
  | zero => exact (nz h).elim
  | some x y law => intro eqn;cases eqn

theorem start (m : Message) (w : Nat → Bool) : forget (before m w 1)=m.startPoint w := by
  rw [before,prefixSum,prefixSum,zero_add,forget_add,←doubleIterate,termPoint]
  simp only [domain,forget_lift,Nat.sub_zero,Message.startPoint]

theorem step (m : Message) (w : Nat → Bool) (i : Nat) :
    before m w (i+1)=before m w i+term m w i := by simp only [before,prefixSum,_root_.add_assoc]

end Domain
end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts
