import Proofs.Curve.VariableBase.Plan
import Proofs.Transaction.Assembly.PrivateValues
import Proofs.Curve.VariableBase.Loop.DoubleWriter

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV
open PackedAdder PointFrame PositionalPorts PoseidonProof TransferInputs RecoveryJoinSplit Reduction FieldTrace
open RecoveryJoinSplit.PallasGroup (G forget lift forget_lift forget_onCurve order_of_nonzero)
open RecoveryJoinSplit.PointAddition (coordinates)
local instance : NeZero baseModulus := ⟨by decide⟩
local instance : Fact baseModulus.Prime := ⟨Tangent.basePrime⟩
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
attribute [local irreducible] Orchard.parameters keys Point.scale

def seed (t : Transfer) (i : Fin 2) (k : Nat) :=
  if k=0 then true else if k<256 then inputData t i 2 (k-1)
  else if k<511 then inputData t i 2 (256+(k-256))
  else if k<766 then inputData t i 6 (k-511) else inputData t i 7 (k-766)

def splitSeed (t : Transfer) (i : Fin 2) (k : Nat) :=
  if k=0 then true else seed t i (510+k)

noncomputable def X (p : G) := (coordinates (forget p)).1
noncomputable def Y (p : G) := (coordinates (forget p)).2
noncomputable def XX (p : G) := X p*X p

structure Input (p q : G) (w : Nat → Bool) : Prop where
  unit : w 0=true
  base : PointAt w 1 (forget p)
  hint : PointAt w 766 (forget q)
  finite : q≠0

theorem seeded {s t} (valid : transferRules Orchard.parameters s t) (i : Fin 2) :
    let p := lift (t.inputs i).gd (valid.2.2 i).1.1
    let w := seed t i
    Input p ((natAt w 511:Int) • p) w := by
  intro p w
  let key := keys Orchard.parameters t.spendingKey
  let ivk := if (t.inputs i).internal then key.internalIvk else key.externalIvk
  have val : natAt w 511=ivk.val := by
    apply readsOfBits
    intro k hk
    simp only [w,seed,ite_eq_right (show ¬511+k=0 by omega),ite_eq_right (show ¬511+k<256 by omega),
      ite_eq_right (show ¬511+k<511 by omega),ite_eq_left (show 511+k<766 by omega),Nat.add_sub_cancel_left]
    rfl
  have bound : ivk.val<scalarModulus := ivk.isLt.trans (by decide : baseModulus<scalarModulus)
  have nz : ivk.val≠0 := by
    unfold ivk
    split
    · exact valid.1.2.2
    · exact valid.1.2.1
  have finite : p≠0 := by
    intro e
    have hp := forget_lift (t.inputs i).gd (valid.2.2 i).1.1
    exact (valid.2.2 i).1.2 (hp.symm.trans (congrArg forget e))
  refine ⟨rfl,?_,?_,?_⟩
  · unfold p
    rw [forget_lift]
    intro k
    simp only [w,seed,ite_eq_right (show ¬1+k.val=0 by omega),ite_eq_left (show 1+k.val<511 by omega)]
    by_cases x : k.val<255
    · rw [ite_eq_left (show 1+k.val<256 by omega),Nat.add_sub_cancel_left]
      change coordinate (t.inputs i).gd k.val=_
      simp only [coordinate,coordBit,ite_eq_left x,ite_eq_left (show k.val<256 by omega)]
    · rw [ite_eq_right (show ¬1+k.val<256 by omega),show 256+(1+k.val-256)=256+(k.val-255) by omega]
      change coordinate (t.inputs i).gd (256+(k.val-255))=_
      simp only [coordinate,coordBit,ite_eq_right x,
        ite_eq_right (show ¬256+(k.val-255)<256 by omega),Nat.add_sub_cancel_left]
  · rw [val,asScale]
    unfold p
    rw [forget_lift]
    intro k
    simp only [w,seed,ite_eq_right (show ¬766+k.val=0 by omega),ite_eq_right (show ¬766+k.val<256 by omega),
      ite_eq_right (show ¬766+k.val<511 by omega),ite_eq_right (show ¬766+k.val<766 by omega),Nat.add_sub_cancel_left]
    change coordBit (coordinates ((t.inputs i).gd.scale (RecoveryJoinSplit.scalar ivk.val))) (Fin.ofNat 510 k.val)=_
    rw [show Fin.ofNat 510 k.val=k from Fin.ext (Nat.mod_eq_of_lt k.isLt)]
  · rw [val,natCast_zsmul]
    intro h
    have e := nsmul_inj_mod.mp (h.trans (zero_smul ℕ p).symm)
    rw [order_of_nonzero p finite,Nat.mod_eq_of_lt bound,Nat.zero_mod] at e
    exact nz e

theorem curveLaw (q : G) (h : q≠0) : Y q*Y q=XX q*X q+5 := by
  cases q with
  | zero => exact (h rfl).elim
  | some x y on =>
    have eqn := (PallasGroup.nonsingular x y).mp on
    exact eqn

structure Hint (p q : G) (w : Nat → Bool) : Prop extends Input p q w where
  square : Reads w 1788 (XX q)
  cube : Reads w 2043 (XX q*X q)
  ys : Reads w 3066 (Y q*Y q)

theorem hintTrace {body : ChipBody} {w p q} (h : Input p q w) (gates : Four.hintGates body) :
    Trace body 1276 3321 1537 w (Hint p q) := by
  simp only [Four.hintGates,Bool.and_eq_true,and_assoc] at gates
  obtain ⟨cx,cy,plus,eqn⟩ := gates
  have start : Trace body 1276 1276 0 w (Input p q) := by
    refine ⟨w,fun _ _ => rfl,fun z keep => ⟨fun i hi => by omega,?_⟩⟩
    exact ⟨(keep 0 (by decide)).symm.trans h.unit,fun k => (keep _ (by omega)).symm.trans (h.base k),
      fun k => (keep _ (by omega)).symm.trans (h.hint k),h.finite⟩
  have x := takeCanonical start h.unit (by decide) (by decide) cx (by decide) (X q) (fun _ r => r.hint.reads.1)
  have y := takeCanonical x h.unit (by decide) (by decide) cy (by decide) (Y q) (fun _ r => r.hint.reads.2)
  have xx := takeField y (by decide) (XX q)
  let cube := XX q*X q
  have data := takeField xx (by decide) cube
  have sum : Trace body 1276 3066 1282 w (fun z => Input p q z ∧ Reads z 1788 (XX q) ∧ Reads z 2043 cube ∧
      Reads z 2811 (cube+5)) := by
    obtain ⟨u,ku,ready⟩ := data
    obtain ⟨v,kv,next⟩ := FieldAdd.completeLiteral (s:=2298) plus (by decide : baseModulus≤2^255)
      u ((ku 0 (by decide)).symm.trans h.unit) (by decide) cube.val
      (ready u (fun _ _ => rfl)).2.2 (ZMod.val_lt cube) (by decide : 5<baseModulus)
    refine ⟨v,agree_trans ku (agree_lower kv (by decide)),fun z ext => ?_⟩
    obtain ⟨sat,d⟩ := ready z (agree_trans kv (agree_lower ext (by decide)))
    obtain ⟨rhs,more⟩ := next z ext
    refine ⟨fun i hi => ?_,d.1.1,d.1.2,d.2,rhs⟩
    by_cases lo : i<514
    · exact sat i lo
    · exact (show 514+(i-514)=i by omega) ▸ more _ (by omega)
  have yy := takeField sum (by decide) (Y q*Y q)
  have done := FourAdd.takeEquality yy eqn (fun _ _ r _ => (same r.2 r.1.2.2.2).mpr (curveLaw q h.finite))
  exact done.map fun _ _ r => ⟨r.1.1,r.1.2.1,r.1.2.2.1,r.2⟩

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV
