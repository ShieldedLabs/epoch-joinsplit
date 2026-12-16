module
public import Ironwood.Commitment.Tree

/-! Only tree calls can contribute to a partial word. This permits the
raw log and the ideal log to differ on transcript compression queries. -/
@[expose] public section
noncomputable section
namespace Ironwood.Commitment
open DriftLab FiatShamir.Blake3

variable {iv : Digest} {l : History}

theorem Safe.producer_filter (ok : Safe iv l) (keep : Key → Bool) (d : Digest) :
    producer (l.filter fun e => keep e.input) d = (producer l d).filter keep := by
  induction l using List.reverseRecOn with
  | nil => simp [producer,Option.filter]
  | append_singleton l e ih =>
    have prev := ih ok.split.1
    rw [List.filter_append]
    by_cases used : keep e.input = true
    · by_cases hit : d = e.output.1 <;> simp [producer,Option.filter,used,hit] at prev ⊢; exact prev
    · by_cases hit : d = e.output.1
      · subst d
        have absent : (producer l e.output.1).filter keep = none := by
          cases read : producer l e.output.1 with
          | none => rfl
          | some k =>
            obtain ⟨a,mem,rfl,eq⟩ := producer_mem read
            have found := ok.here a (List.mem_append_left _ mem)
            rw [eq,ok.here e (by simp)] at found
            simp [← Option.some.inj found,used]
        rw [absent] at prev
        simpa [producer,Option.filter,used] using prev
      · simpa [producer,used,hit] using prev

def isTree (k : Key) : Bool := decide (k.2.2.2.2.toNat ≤ 4)
def treeLog (l : History) := l.filter fun e => isTree e.input

private theorem leaf_tag (n : ℕ) (last : Bool) : (Leaf.flags n last).toNat ≤ 4 := by
  unfold Leaf.flags
  split_ifs <;> decide

private theorem Safe.tree_blocks (ok : Safe iv l) (start : Digest) (counter : BitVec 64)
    (n : ℕ) (last : Bool) (d : Digest) :
    Blocks.read Leaf.flags start counter (treeLog l) n last d =
      Blocks.read Leaf.flags start counter l n last d := by
  induction n generalizing d last with
  | zero => rfl
  | succ n ih =>
    rw [Blocks.read,Blocks.read,treeLog,ok.producer_filter]
    cases read : producer l d with
    | none => rfl
    | some k =>
      obtain ⟨cv,b,ctr,len,tag⟩ := k
      by_cases keep : tag.toNat ≤ 4
      · unfold treeLog isTree at ih
        simp [Option.filter,isTree,keep,ih]
      · have ne : tag ≠ Leaf.flags n last := fun eq => keep (eq.symm ▸ leaf_tag n last)
        simp [Option.filter,isTree,keep,ne,guard]

theorem Safe.tree_extract {α : Type} (ok : Safe iv l) (s : Layout α)
    (n : ℕ) (d : Digest) (base i : ℕ) :
    extract s (treeLog l) n d base i = extract s l n d base i := by
  induction n generalizing d base with
  | zero => simp only [extract,Layout.read,ok.tree_blocks]
  | succ n ih =>
    rw [extract,extract,treeLog,ok.producer_filter]
    cases read : producer l d with
    | none => rfl
    | some k =>
      obtain ⟨cv,⟨a,b⟩,ctr,len,tag⟩ := k
      by_cases keep : tag.toNat ≤ 4
      · unfold treeLog isTree at ih
        simp [Option.filter,isTree,keep,ih]
      · have ne : tag ≠ 4#32 := by rintro rfl; exact keep (by decide)
        simp [Option.filter,isTree,keep,ne,guard]

end Ironwood.Commitment
