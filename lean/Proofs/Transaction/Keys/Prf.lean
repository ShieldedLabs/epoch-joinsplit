import Proofs.Transaction.Notes.Prf

namespace Ironwood.R1CS.Circuit.JoinSplit.KeyDerivation
open HashBased RecoveryJoinSplit RecoveryBlake2 PoseidonProof NoteInput PointFrame PrfExport
open Epoch.Certified.Action (readBytes)
set_option maxRecDepth 8192
attribute [local irreducible] expandSeed readBytes

def spendingKey (w : Nat → Bool) := readBytes w 1 32

theorem seedOnly {n : Nat} (W : Witness n) (g : ChipGroup) (ak nk ext : Nat) (j : Fin 4) (hj : j.val<3) :
    seedBytes (keyRecord g ak nk ext j) W = spendingKey (g.pinVal W 0) := by
  apply Path.bytesEq
  intro k hk
  simp [seedBytes,spendingKey,keyRecord,hj,Path.readBit _ _ _ _ (by exact hk : k<8*32),wire,eval,ChipGroup.pinVal]

theorem emptyData {n : Nat} (W : Witness n) (g : ChipGroup) (ak nk ext : Nat) (j : Fin 4) (hj : j.val<3) :
    (dataBytes (keyRecord g ak nk ext j) W).toArray = #[] := by
  apply Array.eq_empty_of_size_eq_zero
  rw [Vector.size_toArray]
  simp [keyRecord,hj]

private theorem wordBit {n : Nat} (W : Witness n) (g : ChipGroup) (pin : Nat) (k : Fin 256) :
    eval W (fieldSource g 0 pin k.val) = Path.byteBitAt (le 32 (natAt (g.pinVal W 0) pin)) k.val := by
  have bound : natAt (g.pinVal W 0) pin < 2^255 := (Canonical.value (g.pinVal W 0) pin).isLt
  rw [le_bit _ _ (lt_trans bound (by decide : 2^255 < 2^(8*32)))]
  by_cases lo : k.val<255
  · rw [fieldSource,ite_eq_left lo]
    change (g.pinVal W 0 (pin+k.val) ^^ false) = _
    rw [Bool.xor_false]
    simp only [natAt,Canonical.value,BitVec.testBit_toNat,PackedAdder.decode_bit _ _ lo,
      PackedAdder.consecutive,PackedAdder.parity,Bool.xor_false]
  · have last : k.val=255 := by have := k.isLt; omega
    rw [fieldSource,ite_eq_right lo,last,Nat.testBit_lt_two_pow bound]
    rfl

theorem internalSeed {n} (W : Witness n) (g : ChipGroup) (ak nk ext : Nat) :
    seedBytes (keyRecord g ak nk ext 3) W = le 32 (natAt (g.pinVal W 0) ext) := by
  apply Path.bytesEq
  intro k hk
  change Path.byteBitAt (readBytes _ 0 32) k = _
  rw [Path.readBit _ _ _ _ hk,Nat.zero_add]
  exact wordBit W g ext ⟨k,hk⟩

theorem internalData {n} (W : Witness n) (g : ChipGroup) (ak nk ext : Nat) :
    dataBytes (keyRecord g ak nk ext 3) W = le 32 (natAt (g.pinVal W 0) ak) ++ le 32 (natAt (g.pinVal W 0) nk) := by
  apply Path.bytesEq (n := 64)
  intro k hk
  change Path.byteBitAt (readBytes _ 0 64) k = _
  rw [Path.readBit _ _ _ _ hk,Nat.zero_add,bytes_append]
  by_cases left : k<256
  · simpa [keyRecord,left] using wordBit W g ak ⟨k,left⟩
  · simpa [keyRecord,left] using wordBit W g nk ⟨k-256,by change k<512 at hk; omega⟩

structure Pins where
  ak : Nat
  nk : Nat
  spend : Nat
  ext : Nat
  intKey : Nat

def extScalar (sk : Bytes 32) := RecoveryJoinSplit.scalar (expandSeed sk 8)
def intScalar (ext : RecoveryJoinSplit.Scalar) (ak nk : Base) := RecoveryJoinSplit.scalar
  (expandSeed (le 32 ext.val) 0x83 ((le 32 ak.val ++ le 32 nk.val).toArray))

def Derived (p : Pins) (w : Nat → Bool) : Prop :=
  let sk := spendingKey w
  natAt w p.spend = (RecoveryJoinSplit.scalar (expandSeed sk 6)).val ∧
  natAt w p.nk = (baseFromNat (expandSeed sk 7)).val ∧
  natAt w p.ext = (extScalar sk).val ∧ ∀ ak : Base, natAt w p.ak = ak.val →
    natAt w p.intKey = (intScalar (extScalar sk) ak (baseFromNat (expandSeed sk 7))).val

theorem derive {C : ChipCircuit} (p : Pins) (g : ChipGroup)
    (h₀ : Result C (keyRecord g p.ak p.nk p.ext 0) scalarModulus g 0 p.spend)
    (h₁ : Result C (keyRecord g p.ak p.nk p.ext 1) baseModulus g 0 p.nk)
    (h₂ : Result C (keyRecord g p.ak p.nk p.ext 2) scalarModulus g 0 p.ext)
    (h₃ : Result C (keyRecord g p.ak p.nk p.ext 3) scalarModulus g 0 p.intKey)
    {pub W} (sat : C.Satisfies pub W) (placed : checkFramePlacement C.numPackets 0 C.groups.toList) :
    Derived p (g.pinVal W 0) := by
  have a := h₀ sat placed
  have b := h₁ sat placed
  have c := h₂ sat placed
  have d := h₃ sat placed
  rw [seedOnly W g p.ak p.nk p.ext 0 (by decide),emptyData W g p.ak p.nk p.ext 0 (by decide)] at a
  rw [seedOnly W g p.ak p.nk p.ext 1 (by decide),emptyData W g p.ak p.nk p.ext 1 (by decide)] at b
  rw [seedOnly W g p.ak p.nk p.ext 2 (by decide),emptyData W g p.ak p.nk p.ext 2 (by decide)] at c
  rw [internalSeed,internalData] at d
  refine ⟨a,b,c,?_⟩
  intro ak hak
  rw [hak, b, c] at d
  exact d

end Ironwood.R1CS.Circuit.JoinSplit.KeyDerivation
