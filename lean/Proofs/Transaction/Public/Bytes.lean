import Proofs.Hash.Blake3.Matrices
import Spec.Bytes

namespace HashBased.Relations
def lane (v : Bytes n) (i : Fin n) (j : Fin 8) := (v.get i).toBitVec.getLsbD j.val

theorem bytes_ext {x y : Bytes n} (e : ∀ i j, lane x i j = lane y i j) : x = y := by
  apply Vector.ext
  intro i hi
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact e ⟨i,hi⟩ ⟨j,hj⟩

end HashBased.Relations

namespace Epoch.Certified.Action
open HashBased HashBased.Relations Epoch.Matrices
/-- Decode byte j's bit k from pin base + 8*j + k. -/
def readBytes (w : Nat → Bool) (base n : Nat) : Bytes n :=
  Vector.ofFn fun i : Fin n => UInt8.ofBitVec (pack fun j : Fin 8 => w (base+8*i.val+j.val))

theorem byteBit (w : Nat → Bool) (base n : Nat) (i : Fin n) (j : Fin 8) :
    lane (readBytes w base n) i j = w (base+8*i.val+j.val) := by
  change (Vector.ofFn (fun i : Fin n => UInt8.ofBitVec (pack fun k : Fin 8 =>
    w (base+8*i.val+k.val))))[i.val].toBitVec.getLsbD j.val = _
  simp only [Vector.getElem_ofFn]
  rw [BitVec.getLsbD_eq_getElem (h := j.isLt), get_pack _ j]

end Epoch.Certified.Action
