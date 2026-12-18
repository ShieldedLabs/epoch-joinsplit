import Boundary.Compression.Channel

/-! The online version of the byte channel has access only to answers
it asks for. The table interpretation below proves agreement for every
consistent history, including speculative and repeated calls. -/
noncomputable section
namespace Ironwood.Boundary.Channel
open Drift Ironwood.Security Ironwood.Verifier.Query
open Sampling (Consistent record)
variable {X : Type}

/-- Run a continuation after observing bytes, deferring the final block. -/
def receive (next : State → Game X) (s : State) : Bytes → Game X
  | [] => next s
  | x :: xs =>
    let go := fun r : State => receive next {r with pending := r.pending ++ [x]} xs
    if s.pending.length = 64 then .ask (input s) fun a => go (resume s a) else go s

variable (f : Table)

def log (l : Log Raw.O) (calls : List Key) := calls.foldl (record f) l

theorem consistent {l : Log Raw.O} (ok : Consistent f l) (calls : List Key) :
    Consistent f (log f l calls) := by
  induction calls generalizing l with
  | nil => exact ok
  | cons q qs ih => exact ih (Sampling.kept f ok q)

theorem resume_log (l : Log Raw.O) (s : State) (a : Answer) :
    log f l (resume s a).calls = record f (log f l s.calls) (input s) := by
  simp [resume,empty,log]

theorem receive_eq (next : State → Game X) (s : State) (xs : Bytes)
    {l : Log Raw.O} (ok : Consistent f l) :
    let r := absorb f s xs
    Drift.Table.play f (Raw.program (receive next s xs)) (log f l s.calls) =
      Drift.Table.play f (Raw.program (next r)) (log f l r.calls) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [receive]
    by_cases full : s.pending.length = 64
    · rw [ite_eq_left full,Sampling.ask f _ _ _ (consistent f ok _),← resume_log f l s (f (input s))]
      simpa only [absorb,List.foldl_cons,feed,room,ite_eq_left full,compressBuffer] using
        ih {resume s (f (input s)) with pending := (resume s (f (input s))).pending ++ [x]}
    · rw [ite_eq_right full]
      simpa only [absorb,List.foldl_cons,feed,room,ite_eq_right full] using
        ih {s with pending := s.pending ++ [x]}

private theorem weaken {g : Game X} {k m : ℕ} (cap : g.within k) (le : k ≤ m) :
    g.within m := by
  induction g generalizing k m with
  | done => trivial
  | ask i next ih =>
    cases k with
    | zero => exact False.elim cap
    | succ k =>
      cases m with
      | zero => omega
      | succ m => exact fun a => ih a (cap a) (by omega : k ≤ m)

/-- Exact amortized allowance even when a message starts with a full
buffer. The final block can remain pending. -/
theorem receive_within {next : State → Game X} {k : ℕ} (bound : ∀ r, (next r).within k)
    (s : State) (xs : Bytes) {q : ℕ} (valid : s.pending.length ≤ 64)
    (space : s.pending.length + xs.length ≤ 64*(q+1)) :
    (receive next s xs).within (q+k) := by
  induction xs generalizing s q with
  | nil =>
    rw [receive]
    exact weaken (bound s) (Nat.le_add_left k q)
  | cons x xs ih =>
    rw [receive]
    rw [List.length_cons] at space
    split
    · rename_i full
      cases q with
      | zero => omega
      | succ q =>
        rw [Nat.succ_add,Game.within]
        intro a
        apply ih <;> simp [resume,empty]; omega
    · apply ih <;> simp <;> omega

variable {b : ℕ} (h : b ≤ 64) (k : ℕ) (nonce : BitVec 64)

def positionGame (s : State) : Game (Option (Digest × Finset (Fin (2^b)))) :=
  if nonce.toNat ≥ 2^32 then .done none
  else if s.pending.length > 56 then
    .ask (input s) fun a => Sampling.game h k (block (resume s a) 18 nonce)
  else Sampling.game h k (block s 18 nonce)

theorem position_within (s : State) : (positionGame h k nonce s).within 10 := by
  unfold positionGame
  split
  · trivial
  split
  · intro a; exact Sampling.within _ _ _
  · exact weaken (Sampling.within _ _ _) (by decide)

private theorem trace_log (x : Counters.Block) (l : Log Raw.O) (i n : ℕ) :
    Sampling.trace x f l i n = log f l (squeezeKeys x (List.range' i n)) := by
  induction n generalizing i l with
  | zero => rfl
  | succ n ih =>
    rw [Sampling.trace,ih,List.range'_succ]
    rfl

def positionKeys (x : Counters.Block) :=
  squeezeKeys x (List.range (blocks h k ((Counters.group f).1 x)))

theorem position_eq (s : State) {l : Log Raw.O} (ok : Consistent f l) :
    let t := prepare f s 18
    let x := block t 18 nonce
    Drift.Table.play f (Raw.program (positionGame h k nonce s)) (log f l s.calls) =
      if nonce.toNat ≥ 2^32 then (log f l s.calls,none)
      else (log f l (t.calls ++ positionKeys f h k x),draw h k ((Counters.group f).1 x)) := by
  have trial (r : State) :
      let x := block r 18 nonce
      Drift.Table.play f (Raw.program (Sampling.game h k x)) (log f l r.calls) =
        (log f l (r.calls ++ positionKeys f h k x),draw h k ((Counters.group f).1 x)) := by
    intro x
    rw [Sampling.play h k x f _ (consistent f ok _),trace_log]
    simp only [positionKeys,List.range_eq_range',log,List.foldl_append]
  dsimp only [positionGame]
  split
  · rfl
  split
  · rename_i full
    rw [Sampling.ask _ _ _ _ (consistent f ok _),← resume_log f l s (f (input s))]
    simpa [prepare,full,compressBuffer] using trial (resume s (f (input s)))
  · rename_i fits
    simpa [prepare,fits] using trial s

end Ironwood.Boundary.Channel
