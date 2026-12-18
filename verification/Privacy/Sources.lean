import Privacy.Evaluation
import Privacy.Current

/-! Which points supply the OOD equations? The transcript gives both
endpoints at a current point. The preceding fold also gives a reading
of its output there. On a fixed-exit difference this second reading
isolates the odd endpoint whenever the head differs from the fold. -/
noncomputable section
namespace Ironwood.Privacy.RS.Query
open Concrete DriftLab.Binary Ironwood.Commitment.Address Ironwood.Coding
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace Fold
variable {p : Plan} {s : Outer.Schedule} {d : ℕ} {c : Coins s} {t : Input s}

inductive Asked (p : Plan) : ℕ → {n : ℕ} → (Fin n → F) → Prop
  | point {s : Outer.Schedule} {d : ℕ} {c : Coins s} {t : Input s} (a : AtStage p d c t)
      {k : Fin s.shape.depth} {q : Point F s.shape.m k.val} (sent : Sent c k q) :
      Asked p (depth (s := s) d k) (Fin.append q.1 q.2)

variable {w : Masks} {n : ℕ} {x : Fin n → F}

theorem Asked.both (ask : Asked p d x) (view : p.view (scatter w) = 0) (b : Bool) :
    Evaluation.value x (fun a => state p w d (2*a + if b then 1 else 0)) = 0 := by
  cases ask with
  | @point s d c t a k q sent =>
    refine Eq.trans (Evaluation.table q _ _ ?_).symm (a.endpoints view sent b)
    intro i j
    rw [side,current a w k,Ironwood.Commitment.Address.pair]

theorem Asked.next (ask : Asked p d x) (view : p.view (scatter w) = 0) :
    Evaluation.value x (state p w (d+1)) = 0 := by
  have u := ask.both view false
  have v := ask.both view true
  simp only [Bool.false_eq_true,ite_false,ite_true,Nat.add_zero] at u v
  rw [state,Evaluation.combine,u,v]
  simp

variable {i : Fin 13} {v : Fin (recovery i).prefixSize → F}

/-- The two projected tests on an incoming point have determinant
r minus its head. Only that scalar needs to be checked. -/
private theorem incoming {x : Fin (n+1) → F}
    (head : x 0 ≠ (round i p).1)
    (atPoint : Evaluation.value x (state p w i.val) = 0)
    (exit : state p w (i.val+1) = 0) :
    Evaluation.value (Fin.tail x) (fun a => state p w i.val (2*a+1)) = 0 := by
  have h : Evaluation.value (Fin.tail x) (state p w (i.val+1)) = 0 := by
    simp [exit,Evaluation.value,DriftLab.Coding.mle]
  rw [state,Evaluation.combine,challenge,dite_eq_left i.isLt,Fin.eta] at h
  rw [Evaluation.head] at atPoint
  suffices h : (x 0 - (round i p).1) * Evaluation.value (Fin.tail x) (fun a => state p w i.val (2*a+1)) = 0 from
    (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr head)
  linear_combination (1-(round i p).1) * atPoint - (1-x 0) * h

def Source (p : Plan) (i : Fin 13) (x : Fin (recovery i).bits → F) :=
  (∃ (n : ℕ) (q : Fin n → F), Asked p i.val q ∧ Evaluation.Matches x q) ∨
  (∃ (d n : ℕ) (q : Fin (n+1) → F), i.val = d+1 ∧ Asked p d q ∧
    q 0 ≠ (round i p).1 ∧ Evaluation.Matches x (Fin.tail q))

theorem Source.zero {claim : Claim} {x : Fin (recovery i).bits → F}
    (src : Source p i x) (eq : Offline.Equations p claim)
    (view : p.view (scatter w) = 0)
    (layer : layerMap p i.val w = layerMap p i.val (change i p v)) :
    Evaluation.value x (fun a => state p w i.val (2*a+1)) = 0 := by
  change state p w i.val = state p (change i p v) i.val at layer
  have small (a : ℕ) (ha : 2^(recovery i).bits ≤ a) : state p w i.val (2*a+1) = 0 := by
    have fit := (valid i).2.2.2.2.2.1
    rw [layer,outside i v p _ (by omega)]
  rcases src with ⟨n,q,ask,matchQ⟩ | ⟨d,n,q,step,ask,ne,matchQ⟩
  · exact matchQ.zero _ small (ask.both view true)
  apply matchQ.zero _ small
  apply incoming ne
  · rw [step]; exact ask.next view
  rw [state,layer,← state]
  exact funext (vanishes i v eq (Nat.lt_succ_self _))

end Fold
end Ironwood.Privacy.RS.Query
