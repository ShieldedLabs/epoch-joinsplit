import Boundary.Compression.Counters
import Ironwood.Verifier.Prefix

/-! Execute an RSM3 position nonce in the same Game as the attacker.
The read order matters because extraction receives the first-answer log. -/
noncomputable section
namespace Ironwood.Boundary.Sampling
open Drift Ironwood.Security Ironwood.Verifier.Query Counters
open scoped Classical

variable {b : ℕ} (h : b ≤ 64) (k : ℕ) (block : Block)

private def loop (i : ℕ) (seen : Replies) : Game (Option (Digest × Finset (Fin (2^b)))) :=
  if blocks h k seen ≤ i then .done (draw h k seen)
  else if hi : i < 9 then
    .ask (key (block,⟨i,hi⟩)) fun a =>
      loop (i+1) (Function.update seen ⟨i,hi⟩ a)
  else .done none
termination_by 9-i

def game := loop h k block 0 (fun _ => ((0,0),(0,0)))

private theorem within_loop (i : ℕ) (seen : Replies) :
    (loop h k block i seen).within (9-i) := by
  rw [loop]
  split
  · trivial
  split
  · rename_i hi
    rw [show 9-i = 9-(i+1)+1 by omega, Game.within]
    intro a
    exact within_loop (i+1) _
  · trivial
termination_by 9-i

theorem within : (game h k block).within 9 := within_loop h k block 0 _

variable (f : Key → Answer)

def Consistent (l : Log Raw.O) := ∀ q a, l.lookup q = some a → a = f q

def record (l : Log Raw.O) (q : Key) :=
  if l.lookup q = none then l ++ [⟨q,f q⟩] else l

theorem kept {l : Log Raw.O} (ok : Consistent f l) (q : Key) :
    Consistent f (record f l q) := by
  unfold record
  split
  · intro j a
    rw [Log.lookup_append]
    cases e : l.lookup j with
    | some x => simpa using fun eq : x = a => eq ▸ ok j x e
    | none =>
      by_cases h : q = j
      · subst q; simp [Log.lookup]; exact Eq.symm
      · simp [Log.lookup,h]
  · exact ok

/-- Append only previously unseen counters, preserving earlier answers. -/
def trace (l : Log Raw.O) (i : ℕ) : ℕ → Log Raw.O
  | 0 => l
  | n+1 => trace (record f l (block.1,block.2,BitVec.ofNat 64 i,64,24)) (i+1) n

theorem ask {X : Type} (q : Key) (next : Answer → Game X)
    (l : Log Raw.O) (ok : Consistent f l) :
    Drift.Table.play f (Raw.program (.ask q next)) l =
      Drift.Table.play f (Raw.program (next (f q))) (record f l q) := by
  rw [Raw.program,Drift.Table.play,record]
  cases e : l.lookup q with
  | some x => simp [ok q x e]
  | none => simp

private theorem play_loop (l : Log Raw.O) (ok : Consistent f l)
    (i : ℕ) (seen : Replies) (prefixEq : Agree i seen ((group f).1 block))
    (le : i ≤ blocks h k ((group f).1 block)) :
    let z := (group f).1 block
    Drift.Table.play f (Raw.program (loop h k block i seen)) l =
      (trace block f l i (blocks h k z - i),draw h k z) := by
  let z := (group f).1 block
  rw [loop]
  by_cases stop : blocks h k seen ≤ i
  · obtain ⟨used,eq⟩ := locality h k prefixEq stop
    rw [ite_eq_left stop]
    simp [Raw.program,Drift.Table.play,eq,trace,show blocks h k ((group f).1 block) - i = 0 by omega]
  have lt : i < blocks h k z := by
    by_contra! early
    have eq := (locality h k (z := z) (w := seen) (fun j x => (prefixEq j x).symm) early).1
    omega
  have hi := lt.trans_le (Ironwood.Verifier.Query.range h k z).2
  let slot : Fin 9 := ⟨i,hi⟩
  let q := key (block,slot)
  have value : f q = z slot := by
    have e := read (group f).1 (group f).2 block slot
    rw [Prod.mk.eta,Equiv.symm_apply_apply] at e
    exact e
  have next : Agree (i+1) (Function.update seen slot (f q)) z := by
    intro j hj
    by_cases e : j = slot
    · subst j; simp [value]
    · rw [Function.update_of_ne e]
      apply prefixEq
      have ne : j.val ≠ i := fun he => e (Fin.ext he)
      omega
  rw [ite_eq_right stop,dite_eq_left hi,ask f _ _ l ok]
  refine (play_loop _ (kept f ok q) (i+1) _ next lt).trans ?_
  change (_,draw h k z) = (trace block f l i (blocks h k z - i),draw h k z)
  rw [show blocks h k z - i = blocks h k z - (i+1)+1 by omega,trace]
  rfl
termination_by 9-i

theorem play (l : Log Raw.O) (ok : Consistent f l) :
    let z := (group f).1 block
    Drift.Table.play f (Raw.program (game h k block)) l =
      (trace block f l 0 (blocks h k z),draw h k z) :=
  play_loop h k block f l ok 0 _ (fun _ e => False.elim (by omega)) (Nat.zero_le _)

/-- The entire prefix, including any speculative calls and verifier
absorbs, can determine which block will be used. -/
def trial (a : Game Block) :=
  (Raw.program a).bind fun chosen => Raw.program (game h k chosen)

private theorem continueWith (a : Game Block) (l : Log Raw.O) (ok : Consistent f l) :
    let before := Drift.Table.play f (Raw.program a) l
    let z := (group f).1 before.2
    Drift.Table.play f (trial h k a) l =
      (trace before.2 f before.1 0 (blocks h k z),draw h k z) := by
  induction a generalizing l with
  | done x => exact play h k x f l ok
  | ask q next ih =>
    dsimp only
    rw [ask f _ _ l ok,trial,Raw.program,Algo.bind,Drift.Table.play]
    cases e : l.lookup q with
    | some x =>
      have known := ok q x e
      rw [known,record,ite_eq_right (by simp [e])]
      exact ih _ _ ok
    | none =>
      have fresh := kept f ok q
      rw [record,ite_eq_left e] at fresh ⊢
      exact ih _ _ fresh

theorem adaptive (a : Game Block) :
    let before := Drift.Table.play f (Raw.program a) []
    let z := (group f).1 before.2
    Drift.Table.play f (trial h k a) [] =
      (trace before.2 f before.1 0 (blocks h k z),draw h k z) :=
  continueWith h k f a [] (by simp [Consistent,Log.lookup])

end Ironwood.Boundary.Sampling
