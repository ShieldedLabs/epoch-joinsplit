import Boundary.Compression.SkipStream

/-! Field frames with a variable number of absorbed blocks. Untagged
squeezes may retain all four fields. Tagged squeezes retain at most
three, including the case with no fields left after preparation. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Frame
open DriftLab Security FieldStream Ironwood.Inner Ironwood.Commitment Verifier.Query
open scoped Classical
set_option maxHeartbeats 780000
set_option maxRecDepth 5800

variable {n t : ℕ}

def full (x : Fin (n*4+t) → GF128) (i : Fin n) : Chunk :=
  LaneCodec.quad fun j => LaneCodec.bits (x ⟨4*i.val+j.val,by omega⟩)

def last (x : Fin (n*4+t) → GF128) (i : Fin t) := x (Fin.natAdd (n*4) i)

def suffix (y : Fin t → GF128) := Entry.fields (List.ofFn y)

private theorem flatten_fields (cols : List (List GF128)) :
    Entry.fields cols.flatten = cols.flatMap Entry.fields := by
  induction cols with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatten_cons,List.flatMap_cons,← ih]
    exact List.flatMap_append

theorem bytes (x : Fin (n*4+t) → GF128) :
    Entry.fields (List.ofFn x) = send (full x) (suffix (last x)) := by
  rw [List.ofFn_add (n := n*4) (m := t)]
  rw [show ∀ u v, Entry.fields (u ++ v) = Entry.fields u ++ Entry.fields v from
    fun _ _ => List.flatMap_append,List.ofFn_mul,flatten_fields,send]
  refine congrArg₂ List.append ?_ rfl
  rw [List.flatMap_def,List.flatMap_def,List.map_ofFn,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  have four (m : Fin 4 → GF128) :
      Entry.fields (List.ofFn m) = piece (LaneCodec.quad (LaneCodec.bits ∘ m)) := by
    simp only [piece,Entry.quad,Entry.fields,List.ofFn_succ,List.ofFn_zero,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
    rfl
  simp only [Function.comp_apply,four,full]
  apply congrArg piece
  apply congrArg LaneCodec.quad
  funext j
  apply congrArg LaneCodec.bits
  apply congrArg x
  exact Fin.ext (by simp; omega)

def padded (y : Fin t → GF128) : Chunk :=
  LaneCodec.quad fun j => if h : j.val < t then LaneCodec.bits (y ⟨j.val,h⟩) else 0

theorem tail_bytes (y : Fin t → GF128) (fit : t ≤ 4) :
    suffix y = Entry.wire (padded y) (2*t) := by
  rw [Entry.limbs _ (by omega)]
  interval_cases t <;>
    simp only [suffix,Entry.fields,List.flatMap_cons,List.flatMap_nil,List.ofFn_succ,List.ofFn_zero,
      List.flatten_cons,List.flatten_nil,List.append_nil,Entry.le128,List.append_assoc] <;> rfl

def Fits (t bits : ℕ) := if bits > 0 then t ≤ 3 else 0 < t ∧ t ≤ 4

theorem keep (cv : Digest) (calls : List Security.Key) (y : Fin t → GF128)
    (bits : ℕ) (nonce : BitVec 64) (fit : Fits t bits)
    (j : Fin 4) (lt : j.val < t) :
    LaneCodec.quad.symm (Channel.block ⟨cv,suffix y,calls⟩ bits nonce).2 j =
      LaneCodec.bits (y ⟨j.val,lt⟩) := by
  unfold Fits at fit
  have bound : t ≤ 4 := by split at fit <;> omega
  rw [tail_bytes y bound]
  let b := padded y
  let z := (Channel.block ⟨cv,Entry.wire b (2*t),calls⟩ bits nonce).2
  have low (k : Fin 8) (h : k.val < 2*t) : eight z k = eight b k := by
    simp only [z,Channel.block]
    split
    · rename_i pos
      rw [ite_eq_left pos] at fit
      rw [Channel.tagged,eight.apply_symm_apply,ite_eq_right (by omega),Entry.lane b _ _ h]
    · rw [Channel.pack,eight.apply_symm_apply,Entry.lane b _ _ h]
  have eq : LaneCodec.quad.symm z j = LaneCodec.quad.symm b j := by
    apply halves.injective
    fin_cases j
    · exact Prod.ext (low 0 (by simp at lt; omega)) (low 1 (by simp at lt; omega))
    · exact Prod.ext (low 2 (by simp at lt; omega)) (low 3 (by simp at lt; omega))
    · exact Prod.ext (low 4 (by simp at lt; omega)) (low 5 (by simp at lt; omega))
    · exact Prod.ext (low 6 (by simp at lt; omega)) (low 7 (by simp at lt; omega))
  exact eq.trans (by simp only [b,padded,Equiv.symm_apply_apply,dite_eq_left lt])

def parse (ws : Fin n → Chunk) (b : Block) : Fin (n*4+t) → GF128 := fun i =>
  let a := if h : i.val / 4 < n then ws ⟨i.val / 4,h⟩ else b.2
  Verifier.Recovery.value (LaneCodec.quad.symm a ⟨i.val % 4,by omega⟩)

theorem recover (x : Fin (n*4+t) → GF128) (cv : Digest) (calls : List Security.Key)
    (bits : ℕ) (nonce : BitVec 64) (fit : Fits t bits) :
    parse (t := t) (full x) (Channel.block ⟨cv,suffix (last x),calls⟩ bits nonce) = x := by
  funext i
  unfold parse
  split
  · simp only [full,Verifier.Recovery.value,Equiv.symm_apply_apply]
    exact congrArg x (Fin.ext (by simp; omega))
  · have ht : t ≤ 4 := by unfold Fits at fit; split at fit <;> omega
    dsimp only
    rw [keep cv calls (last x) bits nonce fit _ (by simp; omega),Verifier.Recovery.value,
      Equiv.symm_apply_apply,last]
    exact congrArg x (Fin.ext (by simp; omega))

end Ironwood.Boundary.Simulator.Flow.Frame
