import Proofs.Curve.FixedBase.Export
import Proofs.Curve.Order

namespace Ironwood.R1CS.Circuit.JoinSplit.FixedLookup
open PackedAdder PoseidonProof PositionalPorts ParameterCheck RecoveryBlake2
open RecoveryJoinSplit RecoveryJoinSplit.PallasGroup
local instance : Fact baseModulus.Prime := ⟨Tangent.basePrime⟩
set_option maxRecDepth 8192
attribute [local irreducible] Orchard.parameters

/-- Reduction of a 255-bit multiplier input modulo the scalar modulus gives
the very same point, including for inputs above the scalar modulus. -/
theorem asStatement (base : Fin 4) (n : Nat) :
    forget (n • generator base) = ((bases Orchard.parameters).get base).scale (RecoveryJoinSplit.scalar n) := by
  have order := addOrderOf_dvd_natCard (generator base)
  rw [card_eq_scalar] at order
  have same : n • generator base = (n % scalarModulus) • generator base :=
    nsmul_inj_mod.mpr (Nat.mod_mod_of_dvd n order).symm
  have model := scale_eq (generator base) (RecoveryJoinSplit.scalar n)
  change _ = forget ((n % scalarModulus) • generator base) at model
  rw [same,← model]
  simp only [generator,forget_lift]

/-- Carry a certified multiplication across the 255 operand and 510 return
lanes of a key, note or nullifier caller, at the consecutive operand it uses. -/
def verifyCaller {C params width base} (f : Family C params width base) {inv} (cert : Result f inv)
    (ix : PortIndex) (raw : ChildUse) (operand : Nat) : Option (PLift (Global C (fun W =>
      let w := raw.parent.pinVal W raw.parentIndex
      PointAt w raw.site.retPin (((bases Orchard.parameters).get base).scale
        (RecoveryJoinSplit.scalar (natAt w operand)))))) := do
  let a := {raw with child := f.member.group,childIndex := inv,definition := f.chip}
  if h : a.check C ix && a.site.args.size == 255 && a.site.retBits == 510 &&
      (List.range 255).all (fun i => a.source i == wire a.parent a.parentIndex (operand+i)) then
    return ⟨by
      intro pub W sat layout
      dsimp only
      intro k
      simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,and_assoc] at h
      obtain ⟨link,input,result,source⟩ := h
      have arg : scalar (a.child.pinVal W inv) = natAt (a.parent.pinVal W a.parentIndex) operand := by
        apply congrArg BitVec.toNat
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have lane := arithmeticInput sat link (i := i) (by omega)
        rw [source i hi] at lane
        simpa only [Canonical.value,decode_bit _ _ hi,consecutive,parity,Bool.xor_false,
          wire,eval,ChipGroup.pinVal] using lane
      have r := arithmeticReturn sat link (i := k.val) (by rw [result]; exact k.isLt)
      rw [ChildUse.result,evalForm] at r
      have v := cert sat layout k
      rw [asStatement,show scalar (f.member.group.pinVal W inv) = _ from arg] at v
      exact r.trans v⟩
  else none

/-- The viewing-key, note and nullifier frames all add a fixed-base product
to a curve point. Bind their cached square, full addition and multiplier
return to the same caller and conclude the specification's blinded point. -/
def verifyBlinded {C : ChipCircuit} (calls : CallFamilies C) (ix : PortIndex) (fieldUses : Array ChildUse)
    (g : ChipGroup) (inv left right square : Nat) (use : ChildUse) (base : Fin 4) (operand : Nat)
    (fixed : Global C fun W => let w := g.pinVal W inv
      PointAt w right (((bases Orchard.parameters).get base).scale (RecoveryJoinSplit.scalar (natAt w operand)))) :
    Option (PLift (Global C fun W => let w := g.pinVal W inv
      ∀ p : Point, p.onCurve → PointAt w left p →
      PointAt w use.site.retPin (p.add (((bases Orchard.parameters).get base).scale
        (RecoveryJoinSplit.scalar (natAt w operand)))))) := do
  let sq ← PointFrame.fieldWitness? ix g inv fieldUses (squareCall left square) calls.sqr
  let add ← additionProof? ix calls.addIndex calls.add calls.mul calls.sqr calls.addFields
    g inv left right square use
  return ⟨by
    intro pub W sat layout
    dsimp only
    intro p hp pin
    have on := forget_onCurve ((natAt (g.pinVal W inv) operand) • generator base)
    rw [asStatement] at on
    exact add.down sat layout _ _ hp on pin (fixed sat layout) (coordinateSquare sat layout sq pin)⟩

end Ironwood.R1CS.Circuit.JoinSplit.FixedLookup
