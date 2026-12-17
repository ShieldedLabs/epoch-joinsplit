import Boundary.Compression.Burst

/-! The skip message is 63 field elements. Fifteen complete blocks are
absorbed while more input remains. The final three fields stay pending. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open DriftLab Security FieldStream Ironwood.Inner Ironwood.Commitment Verifier.Query
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 5200

def piece (b : Chunk) := Entry.wire b 8
def send {n : ℕ} (ws : Fin n → Chunk) (rest : Channel.Bytes) :=
  (List.ofFn ws).flatMap piece ++ rest

def trailer (m : Skip) := Entry.fields [m 60,m 61,m 62]

private theorem flatten_fields (cols : List (List GF128)) :
    Entry.fields cols.flatten = cols.flatMap Entry.fields := by
  induction cols with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatten_cons,List.flatMap_cons,← ih]
    exact List.flatMap_append

private theorem four (m : Fin 4 → GF128) :
    Entry.fields (List.ofFn m) = piece (LaneCodec.quad (LaneCodec.bits ∘ m)) := by
  simp only [piece,Entry.quad,Entry.fields,List.ofFn_succ,List.ofFn_zero,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  rfl

theorem skip_bytes (m : Skip) :
    Entry.fields (List.ofFn m) = send (chunks m) (trailer m) := by
  rw [List.ofFn_add (n := 15*4) (m := 3)]
  rw [show ∀ x y, Entry.fields (x ++ y) = Entry.fields x ++ Entry.fields y from
    fun _ _ => List.flatMap_append,List.ofFn_mul,flatten_fields,send]
  refine congrArg₂ List.append ?_ ?_
  · rw [List.flatMap_def,List.flatMap_def,List.map_ofFn,List.map_ofFn]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    simp only [Function.comp_apply,four,chunks]
    apply congrArg piece
    apply congrArg LaneCodec.quad
    funext j
    apply congrArg LaneCodec.bits
    apply congrArg m
    exact Fin.ext (by simp; omega)
  · simp only [List.ofFn_succ,List.ofFn_zero]
    rfl

def three (x y z : GF128) : Chunk := ((LaneCodec.bits x,LaneCodec.bits y),(LaneCodec.bits z,0))

theorem bytes_three (x y z : GF128) :
    Entry.fields [x,y,z] = Entry.wire (three x y z) 6 := by
  rw [Entry.limbs _ (by decide)]
  simp only [Entry.fields,List.flatMap_cons,List.flatMap_nil,List.ofFn_succ,List.ofFn_zero,
    List.flatten_cons,List.flatten_nil,List.append_nil,Entry.le128,List.append_assoc]
  rfl

theorem pending (m : Skip) (i : BitVec 64) (j : Fin 3) :
    LaneCodec.quad.symm (Channel.tagged (trailer m) i) (Fin.castSucc j) =
    LaneCodec.bits (m ⟨60+j.val,by omega⟩) := by
  rw [trailer,bytes_three]
  let b := three (m 60) (m 61) (m 62)
  have low (k : Fin 8) (lt : k.val < 6) :
      eight (Channel.tagged (Entry.wire b 6) i) k = eight b k := by
    rw [Channel.tagged,eight.apply_symm_apply,ite_eq_right (by omega),Entry.lane b 6 k lt]
  apply halves.injective
  fin_cases j
  · exact Prod.ext (low 0 (by decide)) (low 1 (by decide))
  · exact Prod.ext (low 2 (by decide)) (low 3 (by decide))
  · exact Prod.ext (low 4 (by decide)) (low 5 (by decide))

theorem pair_tagged (cv : Digest) (x y : GF128) (i : BitVec 64) :
    pair (cv,Channel.tagged (Entry.fields [x,y]) i) = (x,y) := by
  rw [Bridge.pair_bytes]
  let b := Bridge.pair x y
  have low (k : Fin 8) (lt : k.val < 4) :
      eight (Channel.tagged (Entry.wire b 4) i) k = eight b k := by
    rw [Channel.tagged,eight.apply_symm_apply,ite_eq_right (by omega),Entry.lane b 4 k lt]
  have eq : (Channel.tagged (Entry.wire b 4) i).1 = b.1 :=
    Prod.ext (halves.injective (Prod.ext (low 0 (by decide)) (low 1 (by decide))))
      (halves.injective (Prod.ext (low 2 (by decide)) (low 3 (by decide))))
  simp only [pair,scalar,Verifier.Recovery.value]
  rw [eq]
  simp [b,Bridge.pair]

end Ironwood.Boundary.Simulator.Flow
