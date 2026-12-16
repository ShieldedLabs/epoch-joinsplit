import Proofs.Arithmetic.Field.Subtract
import Proofs.Hash.Poseidon.Add

namespace Ironwood.R1CS.Circuit.JoinSplit.FieldSub
open PackedAdder Reduction
set_option maxRecDepth 8192

/-- An honest canonical subtraction extends the caller's preceding pins.
Its two scratch words continue to satisfy all 511 packed adder constraints
after later frame allocations. The left operand can be a word of constants. -/
theorem completeWith {body : ChipBody} {e y raw p : Nat} {x : PinWord}
    (ok : checkWith body e x y raw (raw+256) p) (small : p ≤ 2^255) (w : Nat → Bool) (unit : w 0=true)
    (yBefore : y+255≤raw) (xBefore : ∀ z, Agree raw w z → decode z x 256=decode w x 256)
    (a b : Nat) (av : (decode w x 256).toNat=a) (bv : (Canonical.value w y).toNat=b)
    (ha : a<p) (hb : b<p) :
    ∃ v, Agree raw w v ∧ ∀ z, Agree (raw+511) v z →
      (Canonical.value z (raw+256)).toNat=(a+p-b)%p ∧ ∀ i<511, HoldsAt body z (e+i) := by
  let input := decode w x 256
  let rhs := Canonical.value w y
  let temp : BitVec 256 := ~~~input+rhs.setWidth 256
  let result : BitVec 255 := ~~~(temp.setWidth 255)+(if temp.getLsbD 255 then 0 else BitVec.ofNat 255 p)
  let v1 := install w raw temp.toNat
  let v := install v1 (raw+256) result.toNat
  have k1 : Agree raw w v1 := install_keep w raw temp.toNat
  have k2 : Agree (raw+256) v1 v := install_keep v1 (raw+256) result.toNat
  refine ⟨v,agree_trans k1 (agree_lower k2 (by omega)),fun z ext => ?_⟩
  have z1 : Agree (raw+256) v1 z := agree_trans k2 (agree_lower ext (by omega))
  have z0 : Agree raw w z := agree_trans k1 (agree_lower z1 (by omega))
  have one := (z0 0 (by omega)).symm.trans unit
  have xv := xBefore z z0
  have yv : Canonical.value z y=rhs := (FieldAdd.read_keep z0 yBefore).symm
  have tv : decode z (consecutive raw) 256=temp := by
    simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using installed (w:=w) (x:=temp.toNat) z1
  have rv : Canonical.value z (raw+256)=result := by
    simpa only [Canonical.value,BitVec.ofNat_toNat,BitVec.setWidth_eq] using installed (p:=raw+256) (n:=255) (w:=v1) (x:=result.toNat)
      (by simpa [Nat.add_assoc] using ext : Agree (raw+256+255) v z)
  have flag : z (raw+255)=temp.getLsbD 255 := by
    rw [←tv,decode_bit _ _ (by decide)]
    simp only [consecutive,parity,Bool.xor_false]
  have word1 : decode z (consecutive raw) 256= ~~~(decode z x 256)+(Canonical.value z y).setWidth 256 := by
    rw [tv,xv,yv]
  have word2 : Canonical.value z (raw+256) = ~~~((decode z (consecutive raw) 256).setWidth 255)+
      (if z (raw+255) then 0 else BitVec.ofNat 255 p) := by rw [rv,tv,flag]
  have value : (Canonical.value z y).toNat=b := (congrArg BitVec.toNat yv).trans bv
  constructor
  · simpa only [value] using equationsValue small ha (value.trans_lt hb) ((congrArg BitVec.toNat xv).trans av) word1 word2
  · obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp ok
    intro i hi
    by_cases lo : i<256
    · apply checkAdder_complete first one _ _ lo
      rwa [decodeComplement one,decodePadded]
    · rw [show e+i=(e+256)+(i-256) by omega]
      apply checkAdder_complete second one _ _ (by omega)
      rwa [decodeComplement one,low raw,correction one]

theorem complete {body : ChipBody} {e x y raw p : Nat} (ok : check body e x y raw (raw+256) p)
    (small : p≤2^255) (w : Nat → Bool) (unit : w 0=true) (bx : x+255≤raw) (by' : y+255≤raw)
    (a b : Nat) (av : (Canonical.value w x).toNat=a) (bv : (Canonical.value w y).toNat=b) (ha : a<p) (hb : b<p) :
    ∃ v, Agree raw w v ∧ ∀ z, Agree (raw+511) v z →
      (Canonical.value z (raw+256)).toNat=(a+p-b)%p ∧ ∀ i<511, HoldsAt body z (e+i) := by
  apply completeWith ok small w unit by' _ a b _ bv ha hb
  · intro z h
    rw [decodePadded,decodePadded,FieldAdd.read_keep h bx]
  · rw [decodePadded,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by have := (Canonical.value w x).isLt;change (Canonical.value w x).toNat<2^256;omega)]
    exact av

end Ironwood.R1CS.Circuit.JoinSplit.FieldSub
