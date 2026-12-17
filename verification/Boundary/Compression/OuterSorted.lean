import Boundary.Compression.PositionOrder

/-! A successful raw set is read in strictly increasing wire order. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open Security PositionSwap
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 6500

def ordered {I X : Type} [LinearOrder I] (n : ℕ) (k : (Fin n ↪ I) → Game (Option X))
    (p : Finset I) : Game (Option X) :=
  if h : p.card = n then k (p.orderEmbOfFin h).toEmbedding else .done none

theorem ordered_eq {I X : Type} [LinearOrder I] {n : ℕ}
    (k : (Fin n ↪ I) → Game (Option X)) (e : Fin n ↪ I) :
    ordered n k (Finset.univ.map e) = k (sorted e) := by
  rw [ordered,dite_eq_left (by simp)]
  rfl

theorem ordered_cap {I X : Type} [LinearOrder I] {n q : ℕ} {k : (Fin n ↪ I) → Game (Option X)}
    (cap : ∀ e, (k e).within q) (p : Finset I) : (ordered n k p).within q := by
  unfold ordered
  split
  · exact cap _
  · trivial

end Ironwood.Boundary.Simulator.Flow
