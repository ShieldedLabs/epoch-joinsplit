import Boundary.Compression.Burst

/-! Compose raw games, retaining the ordered first-answer history. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Front
open Drift Security Speculation
open scoped Classical

variable {X Y : Type}
def chain (k : X → Game Y) : Game X → Game Y
  | .done x => k x
  | .ask i next => .ask i fun y => chain k (next y)

theorem chain_cost {m q : ℕ} {p : Game X} {k : X → Game Y}
    (hp : p.within m) (hk : ∀ x, (k x).within q) : (chain k p).within (m+q) := by
  induction p generalizing m with
  | done x =>
    have weaken {p : Game Y} {c d : ℕ} (ok : p.within c) (le : c ≤ d) : p.within d := by
      induction p generalizing c d with
      | done => trivial
      | ask i next ih =>
        cases c with
        | zero => contradiction
        | succ c =>
          cases d with
          | zero => omega
          | succ d => exact fun y => ih y (ok y) (by omega)
    exact weaken (hk x) (by omega)
  | ask i next ih =>
    cases m with
    | zero => contradiction
    | succ m =>
      rw [chain,Nat.succ_add,Game.within]
      exact fun y => ih y (hp y)

theorem chain_play (f : Channel.Table) (p : Game X) (k : X → Game Y) (m : RawLog) :
    let z := Drift.Table.play f (Raw.program p) m
    Drift.Table.play f (Raw.program (chain k p)) m = Drift.Table.play f (Raw.program (k z.2)) z.1 := by
  induction p generalizing m with
  | done x => rfl
  | ask i next ih =>
    simp only [chain,Raw.program,Drift.Table.play]
    split <;> apply ih

end Ironwood.Boundary.Simulator.Flow.Front
