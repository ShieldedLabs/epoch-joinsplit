import Proofs.Transaction.Membership.TreeWitness

namespace Ironwood.R1CS.Circuit.JoinSplit.Path
open HashBased RecoveryJoinSplit

/-- Intermediate digests for the independent membership opening. -/
def nodesFor (cmx : Base) (i : Input) : Nat → Digest
  | 0 => leafHash cmx i.rho
  | n+1 =>
    let prev := nodesFor cmx i n
    let sibling := i.siblings (Fin.ofNat 32 n)
    if i.position.getLsbD n then parentHash n sibling prev else parentHash n prev sibling

theorem lastNode (cmx : Base) (i : Input) : nodesFor cmx i 32=membershipRoot cmx i.rho i.position i.siblings := by
  let go := fun (cur : Digest) (n : Fin 32) =>
    if i.position.getLsbD n.val then parentHash n.val (i.siblings n) cur else parentHash n.val cur (i.siblings n)
  have via {α : Type} {n : Nat} (f : α → Fin n → α) (s : Nat → α)
      (rule : ∀ j : Fin n, f (s j.val) j=s (j.val+1)) : (List.finRange n).foldl f (s 0)=s n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.finRange_succ_last,List.foldl_append,List.foldl_map]
      exact (congrArg (fun x => f x (Fin.last n)) (ih (fun x j => f x j.castSucc) (fun j => rule j.castSucc))).trans
        (rule (Fin.last n))
  exact (via go (nodesFor cmx i) (fun j => by simp only [go,nodesFor,Fin.ofNat_val_eq_self])).symm

def childMessage (cmx : Base) (i : Input) (j : Fin 33) : Bytes 64 :=
  if j.val=0 then le 32 cmx.val ++ le 32 i.rho.val else
    let n := j.val-1
    let cur := nodesFor cmx i n
    let sib := i.siblings (Fin.ofNat 32 n)
    if i.position.getLsbD n then sib ++ cur else cur ++ sib

theorem childHash (cmx : Base) (i : Input) (j : Fin 33) :
    deriveKey (treeContext j) (childMessage cmx i j).toArray=nodesFor cmx i j.val := by
  cases j with
  | mk n hn =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [childMessage,Nat.succ_ne_zero,↓reduceIte,Nat.add_one_sub_one,nodesFor,treeContext]
      split <;> rfl

/-- All 33 complete physical compression assignments on one transfer input
have the exact leaf, all 32 interior payloads, and the corresponding
independent digest at each step. -/
theorem hashFrames {d : ChipDef} (abi : Blake3.Aligned.checkChip d) (writer : Blake3.Aligned.checkWitness d.body)
    (cmx : Base) (i : Input) :
    ∃ frames : (j : Fin 33) → PackedTreeHash d (treeContext j) (childMessage cmx i j),
      (∀ (j : Fin 33) (k : Fin 256), (frames j).values (Blake3.Aligned.outputPin k)=
        byteBitAt (nodesFor cmx i j.val) k.val) ∧
      ∀ k : Fin 256, (frames 32).values (Blake3.Aligned.outputPin k)=
        byteBitAt (membershipRoot cmx i.rho i.position i.siblings) k.val := by
  classical
  let f (j : Fin 33) := (hashComplete abi writer (treeContext j) (childMessage cmx i j)).some
  have all (j : Fin 33) (k : Fin 256) := (f j).digest k
  simp only [childHash] at all
  exact ⟨f,all,fun k => (all 32 k).trans (congrArg (byteBitAt · k.val) (lastNode cmx i))⟩

end Ironwood.R1CS.Circuit.JoinSplit.Path
