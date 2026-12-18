import Boundary.Compression.OuterGame

/-! Opening fields precede authentication, but consumed siblings
follow it. Keep the partially filled channel across all tree calls.
Regrouping the bytes for replay issues no duplicate raw queries. -/
noncomputable section
namespace Ironwood.Boundary.Channel
open Security

theorem receive_valid {X : Type} {next : State → Game X} {k : ℕ}
    (bound : ∀ r, r.pending.length ≤ 64 → (next r).within k)
    (s : State) (xs : Bytes) {q : ℕ} (valid : s.pending.length ≤ 64)
    (space : s.pending.length + xs.length ≤ 64*(q+1)) :
    (receive next s xs).within (q+k) := by
  induction xs generalizing s q with
  | nil =>
    rw [receive]
    exact Simulator.Flow.Squeeze.weaken (bound s valid) (Nat.le_add_left k q)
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

end Ironwood.Boundary.Channel
namespace Ironwood.Boundary.Simulator.Flow
open Drift Security Speculation FieldStream
open scoped Classical
set_option maxHeartbeats 660000
set_option maxRecDepth 5000

theorem known_log {m l : RawLog} {f : Channel.Table} {cs : List Key}
    (ok : Sampling.Consistent f m) (pre : Channel.log f m cs <+: l) :
    Channel.log f l cs = l := by
  have known (i : Key) (used : i ∈ cs) : l.lookup i = some (f i) := by
    obtain ⟨u,rfl⟩ := pre
    rw [Log.lookup_append,Channel.logged _ ok used]
    rfl
  clear pre
  induction cs with
  | nil => rfl
  | cons k ks ih =>
    have old : Sampling.record f l k = l := by
      simp [Sampling.record,known k List.mem_cons_self]
    change Channel.log f (Sampling.record f l k) ks = _
    rw [old]
    exact ih fun i h => known i (List.mem_cons_of_mem _ h)

namespace Squeeze

variable {A X : Type} (s : Split A) (bits : ℕ) (next : Digest → A → Game (Option X))
    (state : Channel.State) (ys : Channel.Bytes) (i : Option (BitVec 64))

def continueAt :=
  Channel.receive (fun t => match i with
    | none => Game.done none
    | some n => prepare s bits next t n) state ys

theorem cost_after {q n : ℕ} (valid : state.pending.length ≤ 64)
    (space : state.pending.length + ys.length ≤ 64*(n+1)) (cap : ∀ d v, (next d v).within q) :
    (continueAt s bits next state ys i).within (n+((s.more+1+q)+1)) := by
  apply Channel.receive_within _ _ _ valid space
  intro t
  cases i with
  | none => trivial
  | some nonce =>
    dsimp only
    rw [prepare]
    split
    · exact fun _ => draw_cap _ _ _ _ cap
    · exact weaken (draw_cap _ _ _ _ cap) (Nat.le_succ _)

theorem after_eq {m l : RawLog} {f : Channel.Table} {cv : Digest} {xs : Channel.Bytes}
    (start : state = Channel.absorb f (Channel.empty cv) xs)
    (ok : Sampling.Consistent f m) (stable : Sampling.Consistent f l)
    (pre : Channel.log f m state.calls <+: l) :
    Drift.Table.play f (Raw.program (continueAt s bits next state ys i)) l =
      Drift.Table.play f (Raw.program (game s bits next cv (xs ++ ys) i)) l := by
  let k := fun t => match i with
    | none => Game.done none
    | some n => prepare s bits next t n
  have h := Channel.receive_eq f k state ys stable
  rw [known_log ok pre] at h
  have j := Channel.receive_eq f k (Channel.empty cv) (xs ++ ys) stable
  rw [Channel.append,← start] at j
  cases i <;> exact h.trans j.symm

end Squeeze
end Ironwood.Boundary.Simulator.Flow
