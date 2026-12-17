import Boundary.Reference
import Review.Proof.Stage

noncomputable section
namespace Review.Backward
open Ironwood Outer Outer.Family Online Commitment
set_option maxRecDepth 6000
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 1200000

variable {U : Type} (l : U → History) (z : U → Exits)

def trees (x : U) := (z x).trees (treeLog (l x))
def last := Stage.answer RS.exitCode (fun x => (trees l z x).third)
  (fun x => (z x).third) (fun x => (z x).column)
def middle := Stage.answer RS.secondary (fun x => (trees l z x).second)
  (fun x => (z x).second) (fun x => (Link.splitColumn F 5 7).symm (last l z x))
def table := Stage.answer RS.primary (fun x => (trees l z x).first)
  (fun x => (z x).first) (fun x => (Link.splitColumn F 4 12).symm (middle l z x))

def price := Stage.price Third.schedule + (Stage.price Second.schedule + Stage.price First.schedule)

theorem cost {g : Bank U}
    (a : Cost l g (fun x => (z x).a) 0) (b : Cost l g (fun x => (z x).b) 0)
    (c : Cost l g (fun x => (z x).c) 0) (p : Cost l g (fun x => (z x).first) 0)
    (q : Cost l g (fun x => (z x).second) 0) (r : Cost l g (fun x => (z x).third) 0)
    (t : Cost l g (fun x => (z x).column) 0) : Cost l g (table l z) price := by
  have h : Cost l g (last l z) (Stage.price Third.schedule) := by
    unfold last
    apply Stage.run _ _ _ _ (by decide) _ r
    · exact fun j => (t.atIdx Fin.elim0).atIdx j
    · exact fun i f h => (Tree.read 2 5 8 rfl 17 i c f h).pad (by decide)
  refine h.use ?_
  intro g₁ u v
  have h' : Cost l g₁ (middle l z) (Stage.price Second.schedule) := by
    unfold middle
    apply Stage.run _ _ _ _ (by decide) _ (q.more u)
    · exact fun j => (v.atIdx (fun i => j (Fin.castAdd 7 i))).atIdx (fun k : Fin 7 => j (Fin.natAdd 5 k))
    · exact fun i f h => (Tree.read 1 4 4 rfl 18 i (b.more u) f h).pad (by decide)
  refine h'.use ?_
  intro g₂ w y
  unfold table
  apply Stage.run _ _ _ _ (by decide) _ (p.more (u.trans w))
  · exact fun j => (y.atIdx (fun i => j (Fin.castAdd 12 i))).atIdx (fun k : Fin 12 => j (Fin.natAdd 4 k))
  · exact fun i f h => (Tree.read 0 4 4 rfl 20 i (a.more (u.trans w)) f h).pad (by decide)

theorem small : price + 32768 ≤ 2^54 := by decide +kernel

end Review.Backward
