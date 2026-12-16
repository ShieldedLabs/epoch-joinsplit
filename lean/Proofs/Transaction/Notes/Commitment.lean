import Proofs.Transaction.Notes.Prf
import Proofs.Curve.FixedBase.Caller

namespace Ironwood.R1CS.Circuit.JoinSplit.NoteInput
open PositionalPorts PoseidonProof RecoveryBlake2 PrfExport PackedAdder RecoveryJoinSplit
open RecoveryJoinSplit.PallasGroup
set_option maxRecDepth 8192
local instance : Fact baseModulus.Prime := ⟨Tangent.basePrime⟩
attribute [local irreducible] Orchard.parameters sinsemillaHash expandSeed payload seed

private theorem fieldAt (w : Nat → Bool) (pin i : Nat) (hi : i<255) :
    w (pin+i) = (natAt w pin).testBit i := by
  simp only [natAt,Canonical.value,BitVec.testBit_toNat,decode_bit _ _ hi,consecutive,parity,Bool.xor_false]

theorem hashMessage (w : Nat → Bool) (pin : Nat) :
    (Message.note pin).bits w = bits (littleNat (payload w).toArray) 576 ++
      bits (natAt w 577) 255 ++ bits (natAt w pin) 255 := by
  apply List.ext_getElem?
  intro i
  simp only [Message.bits,bits,List.getElem?_append,List.getElem?_map,List.length_append,
    List.length_map,List.length_range,Message.width,Nat.reduceAdd]
  by_cases hi : i<1086
  · rw [List.getElem?_range hi,Option.map_some]
    have small : i<(Message.note pin).width := hi
    rw [Message.bit,ite_eq_left small,Message.pin]
    by_cases before : i<831
    · simp only [ite_eq_left before]
      by_cases field : i<576
      · simp only [ite_eq_left field,List.getElem?_range field,Option.map_some,littleBit]
        unfold payload
        exact congrArg some (Path.readBit w 1 72 i field).symm
      · have h : i-576<255 := by omega
        simp only [ite_eq_right field,List.getElem?_range h,Option.map_some]
        rw [show 1+i = 577+(i-576) by omega,fieldAt w 577 _ h]
    · have h : i-831<255 := by omega
      simp only [ite_eq_right before,List.getElem?_range h,Option.map_some]
      rw [fieldAt w pin _ h]
  · simp only [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi : (List.range 1086).length ≤ i),
      Option.map_none,ite_eq_right (by omega : ¬i<831)]
    rw [List.getElem?_eq_none (by simp;omega),Option.map_none]

private theorem noteDomainCurve : Orchard.parameters.qNote.onCurve := by
  have h := Orchard.fixedBasesOnCurve.2.2.2.2.2
  cases e : Orchard.parameters.qNote <;> rw [e] at h
  case identity => trivial
  case affine x y => exact h.2

theorem hashCurve {initial : Point} (onCurve : initial.onCurve) (message : List Bool) : (sinsemillaHash Orchard.parameters initial message).onCurve := by
  unfold sinsemillaHash
  suffices fold : ∀ (cs : List (List Bool)) (p : Point), p.onCurve →
      (cs.foldl (fun a c => (a.add (Orchard.parameters.sinsemilla (chunkDigit c))).add a) p).onCurve from
    fold _ _ onCurve
  intro cs
  induction cs with
  | nil => exact fun p h => h
  | cons c cs ih =>
    intro p hp
    have h := Orchard.sinsemillaOnCurve (chunkDigit c)
    have hs : (Orchard.parameters.sinsemilla (chunkDigit c)).onCurve := by
      cases e : Orchard.parameters.sinsemilla (chunkDigit c) <;> rw [e] at h
      case identity => trivial
      case affine x y => exact h.2
    exact ih _ (add_onCurve _ _ (add_onCurve _ _ hp hs) hp)

theorem openNoteCurve (o : Opening) (pk : Point) (rho : Base) :
    (openNote Orchard.parameters o pk rho).1.onCurve := by
  have h := Orchard.fixedBasesOnCurve.2.2.2.1
  have hb : Orchard.parameters.noteBlinder.onCurve := by
    cases e : Orchard.parameters.noteBlinder <;> rw [e] at h
    case identity => trivial
    case affine x y => exact h.2
  have scaled (s : RecoveryJoinSplit.Scalar) : (Orchard.parameters.noteBlinder.scale s).onCurve := by
    have eqn := scale_eq (lift _ hb) s
    rw [forget_lift] at eqn
    rw [eqn]
    exact forget_onCurve _
  exact add_onCurve _ _ (hashCurve noteDomainCurve _) (scaled _)

/-- The note frame's independent specification, for any compatible opening
and recipient on its input pins. The return includes the complete commitment
point and the psi field word later used by the nullifier. -/
def Result (C : ChipCircuit) (g : ChipGroup) (inv cm psi : Nat) :=
  Global C fun W => let w := g.pinVal W inv
    ∀ (o : Opening) (pk : Point) (rho : Base), payload w = fields o.gd pk o.value →
      natAt w 577 = rho.val → seed w = o.seed →
      PointAt w cm (openNote Orchard.parameters o pk rho).1 ∧
      natAt w psi = (openNote Orchard.parameters o pk rho).2.val

theorem commitment {C : ChipCircuit} {g : ChipGroup} {inv psi rcm h cm : Nat}
    (short : PrfExport.Result C (noteRecord g inv psi false) baseModulus g inv psi)
    (long : PrfExport.Result C (noteRecord g inv psi true) scalarModulus g inv rcm)
    (hash : Global C fun W => let w := g.pinVal W inv; PointAt w h
      (sinsemillaHash Orchard.parameters Orchard.parameters.qNote ((Message.note psi).bits w)))
    (add : Global C fun W => let w := g.pinVal W inv; ∀ p : Point, p.onCurve → PointAt w h p →
      PointAt w cm (p.add (Orchard.parameters.noteBlinder.scale (RecoveryJoinSplit.scalar (natAt w rcm))))) :
    Result C g inv cm psi := by
  intro pub W sat layout
  dsimp only
  intro o pk rho data rh key
  let w := g.pinVal W inv
  obtain ⟨ps,rc⟩ := randomness short long sat layout rho rh
  have v := add sat layout _ (hashCurve noteDomainCurve _) (hash sat layout)
  rw [hashMessage,rh,ps,rc] at v
  have same (x : RecoveryJoinSplit.Scalar) : RecoveryJoinSplit.scalar x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  rw [same] at v
  simp only [rcmValue,psiValue,data,key,fields] at v ps
  exact ⟨v,ps⟩

end Ironwood.R1CS.Circuit.JoinSplit.NoteInput
