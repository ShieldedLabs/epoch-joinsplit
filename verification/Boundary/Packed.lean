import Boundary.Circuit
import Ironwood.Verifier.Arithmetic
import Ironwood.Inner.Word

/-! Decoded field elements already contain the two circuit words,
little endian. No evaluation of a trace or basis change is required
to recover these values. -/
noncomputable section
namespace Ironwood.Boundary
open Inner Ironwood.Composition Commitment Verifier.Arithmetic DriftLab Polynomial Finset
open scoped Classical

private theorem as_sum (x : BitVec 64) :
    evalWord x.toNat = ∑ i : Fin 64, if x.getLsbD i.val then monbijouX64 ^ i.val else 0 := by
  have poly : polyOfNat x.toNat = ∑ i ∈ range 64, if x.getLsbD i then X ^ i else 0 := by
    ext k
    rw [coeff_polyOfNat,BitVec.testBit_toNat,finsetSum_coeff]
    rw [sum_eq_single k]
    · split <;> simp
    · intro j _ ne
      split <;> simp [Ne.symm ne]
    · intro miss
      simp [BitVec.getLsbD_of_ge x k (show 64 ≤ k by simpa using miss)]
  rw [evalWord,poly,map_sum,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  split <;> simp [monbijouX64]

theorem packed_bits (w : Flat) (u : Fin N) :
    LaneCodec.bits (Frobenius.pack gf128TraceBasis w u) =
      R1CS.pack64 (fun i => w (finProdFinEquiv (u,Fin.natAdd 64 i))) ++
      R1CS.pack64 (fun i => w (finProdFinEquiv (u,i.castAdd 64))) := by
  apply LaneCodec.bits.symm.injective
  rw [Equiv.symm_apply_apply,Verifier.Arithmetic.pack,Frobenius.pack,Fin.sum_univ_add
    (a := 64) (b := 64),Verifier.Arithmetic.pair,as_sum,as_sum,map_sum,map_sum,sum_mul]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i _
    rw [basis_low,gf64FromU64_shiftLeft_one,Ironwood.R1CS.getLsbD_pack64]
    cases w (finProdFinEquiv (u,i.castAdd 64)) <;>
      simp only [Inner.pair,DriftLab.R1CS.bit,Bool.false_eq_true,ite_false,ite_true,
        map_zero,zero_mul,add_zero,mul_zero,mul_one]
    rfl
  · apply sum_congr rfl
    intro i _
    rw [basis_high,gf64FromU64_shiftLeft_one,Ironwood.R1CS.getLsbD_pack64]
    cases w (finProdFinEquiv (u,Fin.natAdd 64 i)) <;>
      simp only [Inner.pair,DriftLab.R1CS.bit,Bool.false_eq_true,ite_false,ite_true,
        map_zero,zero_mul,zero_add,mul_zero,mul_one]
    rfl

variable {C : Ironwood.R1CS.ChipCircuit} (d : Dimensions C)

def half (x : BitVec 128) (i : ℕ) : BitVec 64 :=
  if i%2 = 0 then x.setWidth 64 else x.extractLsb' 64 64

theorem unpack_half (w : Packed) (i : Fin C.numWords) :
    words d (bits w) i = half (LaneCodec.bits (w ⟨i.val/2,by have := d.words; unfold N; omega⟩)) i.val := by
  let u : Fin N := ⟨i.val/2,by have := d.words; unfold N; omega⟩
  have pair := packed_bits (bits w) u
  rw [bits,Frobenius.pack_unpack] at pair
  rw [half, pair]
  split
  · rw [BitVec.setWidth_append_eq_right]
    apply congrArg Ironwood.R1CS.pack64
    funext j
    apply congrArg (bits w)
    apply Fin.ext
    rw [word_index,Fin.val_castAdd]
    dsimp [u]
    omega
  · rw [BitVec.extractLsb'_append_eq_left]
    apply congrArg Ironwood.R1CS.pack64
    funext j
    apply congrArg (bits w)
    apply Fin.ext
    rw [word_index,Fin.val_natAdd]
    dsimp [u]
    omega

open Ironwood.R1CS.Circuit.JoinSplit

/-- Read the low or high half of a decoded field element directly. -/
def readPacked (w : Packed) : Ironwood.R1CS.Witness (2^21) := fun i =>
  half (LaneCodec.bits (w ⟨i.val/2,by unfold N; omega⟩)) i.val

def decode (groups : RootGroups) (x : Security.Public) (w : Packed) :=
  (TransferProof.decode groups x (readPacked w)).map Prod.snd

theorem opens (cert : Recovery.Certificate C) (x : Security.Public) (w : Packed)
    (sol : Solves (binary d x) w) :
    ∃ t, decode cert.root.groups x w = some t ∧ Security.Opens x t := by
  obtain ⟨s,t,decoded,encoded,valid⟩ := Recovery.sound cert x _
    (satisfies d cert.publicSize x w sol)
  have same : words d (bits w) = fun i => readPacked w (i.cast d.words) :=
    funext (unpack_half d w)
  have resize {n : ℕ} (h : n = 2^21) :
      TransferProof.decode cert.root.groups x (fun i => readPacked w (i.cast h)) =
        TransferProof.decode cert.root.groups x (readPacked w) := by subst n; rfl
  rw [Recovery.extract,same,resize] at decoded
  exact ⟨t,by rw [decode,decoded]; rfl,s,encoded,valid⟩

end Ironwood.Boundary
