import Boundary.Compression.OuterStage

/-! The fold schedule has fixed sizes. Include early parser failures
and the extra preparation compression in the same call bound. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Lane
open DriftLab Folding Security FieldStream Ironwood.Inner
open Ironwood.Outer
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 5800

variable {s : Shape} {D : Type} {O : D → Type} (r : Lane s O) {X : Type}

def price (s : Shape) (n : ℕ) :=
  (Format.header s).blocks + (Split.probes s n).more + (s.fresh n * 2)/4 +
    Split.workMore (Split.count s n) + 4

def invoice (s : Shape) : ℕ → ℕ
  | 0 => 0
  | n+1 => price s n + invoice s n

theorem end_cap {n q : ℕ} (x : State GF128 s (n+1)) (h : Wire.Header GF128 s)
    (p : Points GF128 s n) (cv : Digest) (w : WireIn)
    {go : Then s n X} (cap : ∀ d v y, y.count = s.fresh n → (go d v y).within q) :
    (r.endGame x h p cv w go).within
      ((s.fresh n * 2)/4 + ((Split.workMore (Split.count s n)+1+q)+1)) := by
  dsimp only [endGame]
  split
  · trivial
  split
  · exact (Format.pairs s n r.positive).within (r.mix (n := n)) _ _ _ (q := q)
      (fun _ _ => trivial)
  · apply (Format.pairs s n r.positive).within (r.mix (n := n)) (q := q)
    intro d c
    split
    · trivial
    · exact cap _ _ _ rfl

theorem one_cap {n q : ℕ} (x : State GF128 s (n+1)) (cv : Digest) (w : WireIn)
    {go : Then s n X} (cap : ∀ d v y, y.count = s.fresh n → (go d v y).within q) :
    (r.oneGame x cv w go).within (price s n + q) := by
  dsimp only [oneGame]
  split
  · trivial
  rename_i h v _
  refine Squeeze.weaken ((Format.header s).within (Split.probes s n) h cv _
    (next := fun d p => r.endGame x h p d v go)
    (fun d p => r.end_cap x h p d v cap)) ?_
  unfold price
  omega

theorem within {n q : ℕ} (x : State GF128 s n) (cv : Digest) (w : WireIn)
    {go : Then s 0 X} (cap : ∀ d v y, y.count = (if n = 0 then x.count else s.fresh 0) → (go d v y).within q) :
    (r.game go n cv w x).within (invoice s n+q) := by
  induction n generalizing cv w with
  | zero => simpa only [game,invoice,Nat.zero_add] using cap cv w x rfl
  | succ n ih =>
    rw [game,invoice,Nat.add_assoc]
    refine r.one_cap _ _ _ (fun d u y eq => ih y d u ?_)
    intro f v t count
    apply cap
    rw [count,eq]
    split
    · subst n; rfl
    · rfl

theorem all_stages :
    invoice First.shape First.shape.depth = 97 ∧ invoice Second.shape Second.shape.depth = 81 ∧
      invoice Third.shape Third.shape.depth = 102 := by decide

end Ironwood.Boundary.Simulator.Flow.Lane
