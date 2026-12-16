import Proofs.Transaction.Keys.Prf
import Proofs.Transaction.Keys.Validity
import Proofs.Transaction.Notes.Export

namespace Ironwood.R1CS.Circuit.JoinSplit.KeyDerivation
open PositionalPorts NoteInput PackedAdder PoseidonProof RecoveryJoinSplit PointFrame
set_option maxRecDepth 8192
attribute [local irreducible] Orchard.parameters expandSeed sinsemillaHash Point.add Point.scale

theorem message (w : Nat → Bool) (ak nk : Nat) :
    (Message.keys ak nk).bits w = bits (natAt w ak) 255 ++ bits (natAt w nk) 255 := by
  apply List.ext_getElem?
  intro i
  simp only [Message.bits,bits,List.getElem?_append,List.getElem?_map,List.length_map,List.length_range,
    Message.width]
  by_cases hi : i<510
  · rw [List.getElem?_range hi,Option.map_some,Message.bit,ite_eq_left (show i<(Message.keys ak nk).width from hi),Message.pin]
    by_cases lo : i<255
    · rw [ite_eq_left lo,ite_eq_left lo,List.getElem?_range lo,Option.map_some]
      simp only [natAt,Canonical.value,BitVec.testBit_toNat,decode_bit _ _ lo,consecutive,parity,Bool.xor_false]
    · have right : i-255<255 := by omega
      rw [ite_eq_right lo,ite_eq_right lo,List.getElem?_range right,Option.map_some]
      simp only [natAt,Canonical.value,BitVec.testBit_toNat,decode_bit _ _ right,consecutive,parity,Bool.xor_false]
  · rw [List.getElem?_eq_none (by simp;omega), Option.map_none,ite_eq_right (by omega),
      List.getElem?_eq_none (by simp;omega),Option.map_none]

private theorem qCurve : Orchard.parameters.qIvk.onCurve := by
  have h := Orchard.fixedBasesOnCurve.2.2.2.2.1
  cases e : Orchard.parameters.qIvk <;> rw [e] at h
  case identity => trivial
  case affine x y => exact h.2

def hashPoint (w : Nat → Bool) (p : Pins) :=
  sinsemillaHash Orchard.parameters Orchard.parameters.qIvk ((Message.keys p.ak p.nk).bits w)

def BlindAt (w : Nat → Bool) (left right operand : Nat) := ∀ pt : Point, pt.onCurve → PointAt w left pt →
  PointAt w right (pt.add (Orchard.parameters.ivkBlinder.scale (RecoveryJoinSplit.scalar (natAt w operand))))

structure Returned (w : Nat → Bool) (p : ReturnPins) (sk : HashBased.Bytes 32) : Prop where
  valid : (keys Orchard.parameters sk).valid
  nk : natAt w p.nk = (keys Orchard.parameters sk).nk.val
  externalIvk : natAt w p.externalIvk = (keys Orchard.parameters sk).externalIvk.val
  internalIvk : natAt w p.internalIvk = (keys Orchard.parameters sk).internalIvk.val

  domain : TransferHash.keyLegal (keys Orchard.parameters sk)

private theorem extractRead {w pin pt} (h : PointAt w pin pt) : natAt w pin = pt.extract.val := by
  have a := h.reads.1
  cases pt <;> exact a

private theorem keyNonzero {w : Nat → Bool} {pin : Nat} {x : Base}
    (nz : ∃ k : Fin 255, w (pin+k.val) = true) (word : natAt w pin = x.val) : x.val ≠ 0 := by
  obtain ⟨k,b⟩ := nz
  have h := PointFrame.readBit (a := x) word k.isLt
  change w (pin+k.val) = x.val.testBit k.val at h
  rw [b] at h
  intro zero
  rw [zero,Nat.zero_testBit] at h
  contradiction

/-- The key frame implements the independent spending-key derivation,
including the internal scope's PRF seed and the full authorization-point check. -/
theorem returned {w : Nat → Bool} (p : Pins) (r : ReturnPins) (hpin : Nat)
    (prfs : Derived p w) (nkpin : p.nk = r.nk)
    (auth : PointAt w p.ak (Orchard.parameters.spendGenerator.scale (RecoveryJoinSplit.scalar (natAt w p.spend))))
    (hash : PointAt w hpin (hashPoint w p))
    (domain : TransferHash.Legal (.keys 1024 2561) ((Message.keys p.ak p.nk).bits w))
    (external : BlindAt w hpin r.externalIvk p.ext) (internal : BlindAt w hpin r.internalIvk p.intKey)
    (nonid : ∃ k : Fin 510, w (p.ak+k.val)=true)
    (nonext : ∃ k : Fin 255, w (r.externalIvk+k.val)=true)
    (nonint : ∃ k : Fin 255, w (r.internalIvk+k.val)=true) :
    Returned w r (spendingKey w) := by
  obtain ⟨sp,nk,ex,ik⟩ := prfs
  let sk := spendingKey w
  let ak := Orchard.parameters.spendGenerator.scale (RecoveryJoinSplit.scalar (expandSeed sk 6))
  have reduce (x : RecoveryJoinSplit.Scalar) : RecoveryJoinSplit.scalar x.val = x :=
    Fin.ext (Nat.mod_eq_of_lt x.isLt)
  rw [sp,reduce] at auth
  change PointAt w p.ak ak at auth
  have hx := extractRead auth
  specialize ik _ hx
  let h := hashPoint w p
  have curve : h.onCurve := NoteInput.hashCurve qCurve _
  have e := extractRead (external h curve hash)
  have i := extractRead (internal h curve hash)
  rw [ex,reduce] at e
  rw [ik,reduce] at i
  have hh : h = sinsemillaHash Orchard.parameters Orchard.parameters.qIvk
      (bits ak.extract.val 255 ++ bits (baseFromNat (expandSeed sk 7)).val 255) := by
    unfold h hashPoint
    rw [message,hx,nk]
  rw [hh] at i e
  have ok : ak ≠ .identity := by
    intro bad
    obtain ⟨k,one⟩ := nonid
    have v := auth k
    rw [bad,one] at v
    simp only [PointAddition.coordinates,coordBit,ZMod.val_zero,Nat.zero_testBit,ite_self] at v
    exact Bool.noConfusion v
  refine ⟨⟨ok,keyNonzero nonext e,keyNonzero nonint i⟩,nkpin ▸ nk,e,i,?_⟩
  rw [message,hx,nk] at domain
  simp only [TransferHash.keyLegal,TransferHash.keyMessage,keys]
  exact domain

end Ironwood.R1CS.Circuit.JoinSplit.KeyDerivation
