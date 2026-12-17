import Proofs.Recovery.Certificate

/-! A transfer only observes these spans of the logical witness. Use
word offsets relative to the indicated frame invocation. A path reads
the two direction words and the four sibling words at each level. -/
namespace Ironwood.Boundary.TransferWords
open Ironwood.R1CS Ironwood.R1CS.Circuit Ironwood.R1CS.Circuit.JoinSplit
open Epoch.Certified.Action (readBytes byteBit)
open PoseidonProof RecoveryJoinSplit
set_option maxHeartbeats 500000

def span (g : ChipGroup) (i start count : Nat) :=
  (List.range count).map fun j => g.wordBase+i*g.body.wordStride+(start+j)

def branch (g : RootGroups) (i : Nat) :=
  span g.input i 11 9 ++ span g.input i 60 9 ++
  span g.output i 4 8 ++ span g.output i 52 8 ++ span g.output i 100 5 ++
  span g.path i 12 2 ++
  (List.range 32).flatMap fun k => span g.path i (18+12*k) 4

def needed (g : RootGroups) :=
  span g.keys 0 0 4 ++ branch g 0 ++ branch g 1

def mapped (a : Array Nat) (g : RootGroups) : Bool :=
  (needed g).all fun i => decide (26 ≤ i ∧ i < 2^21 ∧ a.getD (i/2) (2^20) < 2^20)

theorem length (g : RootGroups) : (needed g).length = 342 := by
  have spans (h : ChipGroup) (i a n : Nat) : (span h i a n).length = n := by simp [span]
  have part (i : Nat) : (branch g i).length = 169 := by
    have many (xs : List Nat) :
        (xs.flatMap fun k => span g.path i (18+12*k) 4).length = xs.length*4 := by
      induction xs with
      | nil => rfl
      | cons k xs ih => rw [List.flatMap_cons,List.length_append,spans,ih,List.length_cons]; omega
    simp only [branch,List.length_append,spans,many,List.length_range]
  rw [needed,List.length_append,List.length_append,spans,part,part]

variable {n : Nat} {w z : Witness n}

def Same (w z : Witness n) (xs : List Nat) :=
  ∀ i : Fin n, i.val ∈ xs → w i = z i

private theorem Same.split {xs ys : List Nat} (h : Same w z (xs ++ ys)) :
    Same w z xs ∧ Same w z ys :=
  ⟨fun i m => h i (List.mem_append_left _ m),fun i m => h i (List.mem_append_right _ m)⟩

private theorem pin {g : ChipGroup} {i a m : Nat} (h : Same w z (span g i a m))
    (k : Nat) (lo : a*64 < k) (hi : k ≤ (a+m)*64) :
    g.pinVal w i k = g.pinVal z i k := by
  have nz : k ≠ 0 := by omega
  have mem : g.wordBase+i*g.body.wordStride+(k-1)/64 ∈ span g i a m := by
    exact List.mem_map.mpr ⟨(k-1)/64-a,List.mem_range.mpr (by omega),by omega⟩
  simp only [ChipGroup.pinVal,ChipGroup.pinRef,ite_eq_right nz,Witness.bit]
  split
  · rw [h _ mem]
  · rfl

variable {u v : Nat → Bool}

private theorem bytes {a : Nat} (h : ∀ j < 256, u (a+j) = v (a+j)) :
    readBytes u a 32 = readBytes v a 32 := by
  apply HashBased.Relations.bytes_ext
  intro i j
  rw [byteBit,byteBit,Nat.add_assoc]
  exact h _ (by omega)

private theorem number {a b : Nat} (h : ∀ j < b, u (a+j) = v (a+j)) :
    PackedAdder.decode u (PackedAdder.consecutive a) b =
    PackedAdder.decode v (PackedAdder.consecutive a) b := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [PackedAdder.decode_bit _ _ hk,PackedAdder.consecutive,PackedAdder.parity,
    Bool.xor_false,h k hk]

private theorem field {a : Nat} (h : ∀ j < 255, u (a+j) = v (a+j)) :
    natAt u a = natAt v a := congrArg BitVec.toNat (number h)

private theorem point (s : PrivatePoint.Site)
    (h : ∀ j < 511, u (s.x+j) = v (s.x+j)) : s.point u = s.point v := by
  unfold PrivatePoint.Site.point
  rw [field (a := s.x) (fun j hj => h j (by omega)),
    field (a := s.y) (u := u) (v := v) (fun j hj => by
      rw [PrivatePoint.Site.y,Nat.add_assoc]; exact h _ (by omega))]

variable (g : RootGroups)

private theorem branch_eq (i : Nat) (h : Same w z (branch g i)) :
    NoteInput.inputNote (g.input.pinVal w i) = NoteInput.inputNote (g.input.pinVal z i) ∧
    Path.position (g.path.pinVal w i) = Path.position (g.path.pinVal z i) ∧
    Path.neighbor (g.path.pinVal w i) = Path.neighbor (g.path.pinVal z i) ∧
    NoteInput.outputNote (g.output.pinVal w i) = NoteInput.outputNote (g.output.pinVal z i) := by
  obtain ⟨t,siblings⟩ := h.split
  obtain ⟨t,dirs⟩ := t.split
  obtain ⟨t,payment⟩ := t.split
  obtain ⟨t,pk⟩ := t.split
  obtain ⟨t,gd⟩ := t.split
  obtain ⟨first,last⟩ := t.split
  refine ⟨?_,?_,?_,?_⟩
  · unfold NoteInput.inputNote NoteInput.inputOpening NoteInput.amount
    rw [InputNote.mk.injEq]
    refine ⟨?_,?_,?_⟩
    · rw [Opening.mk.injEq]
      refine ⟨?_,?_,?_⟩
      · apply point; intro j hj; apply pin first <;> simp [VariableBase.inputGd] <;> omega
      · apply bytes; intro j hj; apply pin last <;> simp [NoteInput.input] <;> omega
      · apply number; intro j hj; apply pin last <;> simp [NoteInput.input] <;> omega
    · exact pin first _ (by decide) (by decide)
    · apply congrArg baseFromNat
      apply field
      intro j hj
      apply pin last <;> simp [NoteInput.input] <;> omega
  · have eq : (fun j : Fin 32 => g.path.pinVal w i (Path.direction j.val)) =
        (fun j : Fin 32 => g.path.pinVal z i (Path.direction j.val)) := by
      funext j
      exact pin dirs _ (by unfold Path.direction; omega) (by unfold Path.direction; omega)
    unfold Path.position
    rw [eq]
  · funext j
    have sub : Same w z (span g.path i (18+12*j.val) 4) :=
      fun l m => siblings l (List.mem_flatMap.mpr ⟨j.val,List.mem_range.mpr j.isLt,m⟩)
    apply bytes
    intro k hk
    exact pin sub _ (by unfold Path.sibling Path.node; omega) (by unfold Path.sibling Path.node; omega)
  · unfold NoteInput.outputNote NoteInput.amount
    rw [Output.mk.injEq]
    constructor
    · rw [Opening.mk.injEq]
      refine ⟨?_,?_,?_⟩
      · apply point; intro j hj; apply pin gd <;> simp [NoteInput.outputGd] <;> omega
      · apply bytes; intro j hj; apply pin payment <;> simp [NoteInput.output] <;> omega
      · apply number; intro j hj; apply pin payment <;> simp [NoteInput.output] <;> omega
    · apply point; intro j hj; apply pin pk <;> simp [NoteInput.outputPk] <;> omega

theorem transfer (h : Same w z (needed g)) :
    TransferProof.transfer g w = TransferProof.transfer g z := by
  obtain ⟨t,b⟩ := h.split
  obtain ⟨key,a⟩ := t.split
  have both (i : Fin 2) : Same w z (branch g i.val) := by
    rcases i with ⟨i,hi⟩
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · exact a
    · exact b
  unfold TransferProof.transfer
  rw [Transfer.mk.injEq]
  refine ⟨?_,?_,?_⟩
  · apply bytes
    intro j hj
    exact pin key _ (by omega) (by omega)
  · funext i
    obtain ⟨input,pos,path,_⟩ := branch_eq g _ (both i)
    rw [input,pos,path]
  · funext i
    exact (branch_eq g _ (both i)).2.2.2

end Ironwood.Boundary.TransferWords
