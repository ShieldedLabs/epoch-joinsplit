import Boundary.Compression.EntryBinding

/-! Two concrete frames. Each group is sent as ordinary little-endian
bytes. There is no absorb call between the last public words and the root. -/
noncomputable section
namespace Ironwood.Boundary.Entry
open DriftLab FiatShamir.Blake3 Ironwood.Commitment Ironwood.Verifier.Query
open Channel (Bytes limb pack u32)
set_option maxHeartbeats 1000000

def wire (b : Block) (n : ℕ) : Bytes := List.ofFn fun i : Fin (8*n) =>
  let x := (eight b ⟨(i.val/8)%8,by omega⟩)
  (BitVec.ofFin x).extractLsb' (8*(i.val%8)) 8

@[simp] theorem wire_len (b : Block) (n : ℕ) : (wire b n).length = 8*n := by simp [wire]

theorem lane (b : Block) (n : ℕ) (i : Fin 8) (lt : i.val < n) :
    limb (wire b n) i.val = eight b i := by
  let x := BitVec.ofFin (eight b i)
  have byte (j : ℕ) (hj : j < 8) :
      ((wire b n)[8*i.val+j]?).getD 0 = x.extractLsb' (8*j) 8 := by
    rw [List.getElem?_eq_getElem (by rw [wire_len]; omega)]
    simp only [wire,List.getElem_ofFn,Option.getD_some,show (8*i.val+j)/8%8 = i.val by omega,
      show (8*i.val+j)%8 = j by omega]
    rfl
  have part (k : ℕ) (hk : k < 2) :
      u32 (wire b n) (2*i.val+k) = x.extractLsb' (32*k) 32 := by
    unfold u32
    rw [show 4*(2*i.val+k) = 8*i.val+4*k by omega]
    simp only [Nat.add_assoc]
    rw [byte _ (by omega),byte _ (by omega),byte _ (by omega),byte _ (by omega)]
    rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by omega),
      BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by omega),
      BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by omega)]
    rw [show 8*(4*k)=32*k by omega]
  apply Fin.ext
  have low := part 0 (by decide)
  simp only [Nat.add_zero,Nat.mul_zero] at low
  rw [limb,low,part 1 (by decide),Fin.val_ofNat,Nat.or_comm,← BitVec.toNat_append,
    Nat.mul_one,BitVec.extractLsb'_append_extractLsb',Nat.mod_eq_of_lt x.isLt]
  rfl

theorem pad (b : Block) (n i : ℕ) (ge : n ≤ i) : limb (wire b n) i = 0 := by
  have zero (j : ℕ) (le : 8*i ≤ j) : ((wire b n)[j]?).getD 0 = 0 := by
    rw [List.getElem?_eq_none (by rw [wire_len]; omega)]
    rfl
  unfold limb u32
  iterate 8 rw [zero _ (by omega)]
  rfl

theorem full (b : Block) : pack (wire b 8) = b := by
  unfold Channel.pack
  exact eight.symm_apply_eq.mpr (funext fun i => lane b 8 i i.isLt)

theorem header_tail (x : Security.Public) (root : Digest) :
    let b := Header.blocks x root (Fin.last 3)
    pack (wire b 6) = b := by
  intro b
  apply eight.symm_apply_eq.mpr
  funext i
  by_cases lt : i.val < 6
  · exact lane b 6 i lt
  rw [pad _ _ _ (by omega)]
  have z : b.2.2 = 0 := by
    change Header.padded x 31 ++ Header.padded x 30 = (0 : BitVec 128)
    simp only [Header.padded,dite_eq_right (by decide : ¬ 31 < 26),dite_eq_right (by decide : ¬ 30 < 26)]
    rfl
  rcases show i = 6 ∨ i = 7 by omega with rfl|rfl
  · change 0 = (Ironwood.Verifier.Query.halves b.2.2).1
    rw [z]; rfl
  · change 0 = (Ironwood.Verifier.Query.halves b.2.2).2
    rw [z]; rfl

end Ironwood.Boundary.Entry
