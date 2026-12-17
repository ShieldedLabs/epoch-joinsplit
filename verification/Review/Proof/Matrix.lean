import Review.Proof.Coefficients
import Ironwood.Coding.Decode.Rational

noncomputable section
namespace Review.Solver
open Ironwood Ironwood.Coding.Decode Polynomial
open scoped Classical
variable {U : Type} {l : U → Commitment.History} {g : Bank U} {n m d : ℕ}

abbrev Mat := Ironwood.Coding.Decode.Matrix F
abbrev box (a : Mat) := ((a.a,a.b),(a.c,a.d))
abbrev output (c : Change F) := (box c.mat,c.weights)
abbrev Small (d : ℕ) (a : U → Mat) := ∀ x, (a x).Bounded 0 (d,d)

theorem fit {p : U → Poly}
    (h : ∀ x, Ironwood.Coding.Decode.Matrix.Fits (p x) 0 d) : Fits d p := by
  intro x
  rcases h x with e|e
  · simp [e]
  · exact e

theorem small_mono {a : U → Mat} (h : Small d a) (le : d ≤ n) : Small n a := by
  intro x
  obtain ⟨p,q,r,s⟩ := h x
  exact ⟨p.mono le,q.mono le,r.mono le,s.mono le⟩

private theorem times {a b c e : U → Poly}
    (aa : Cost l g a 0) (bb : Cost l g b 0) (cc : Cost l g c 0) (ee : Cost l g e 0)
    (ha : Fits d a) (hb : Fits d b) (hc : Fits d c) (he : Fits d e) :
    Cost l g (fun x => a x * b x + c x * e x) (3 * (2*d+1)^2) := by
  have prod {u v : U → Poly} (hu : Fits d u) (hv : Fits d v) :
      Fits (2*d) (fun x => u x * v x) := fun x =>
    natDegree_mul_le.trans (by rw [two_mul]; exact Nat.add_le_add (hu x) (hv x))
  have lhs := aa.polyMul bb ha hb
  have rhs := cc.polyMul ee hc he
  refine (lhs.polyAdd rhs (prod ha hb) (prod hc he)).pad ?_
  nlinarith

theorem product {a b : U → Mat} (ha : Small d a) (hb : Small d b)
    (wa : Cost l g (fun x => box (a x)) 0) (wb : Cost l g (fun x => box (b x)) 0) :
    Cost l g (fun x => box ((a x).mul (b x))) (12 * (2*d+1)^2) := by
  have entry := @times U l g d
  refine (Cost.pair (Cost.pair
    (entry wa.fst.fst wb.fst.fst wa.fst.snd wb.snd.fst ?_ ?_ ?_ ?_)
    (entry wa.fst.fst wb.fst.snd wa.fst.snd wb.snd.snd ?_ ?_ ?_ ?_))
    (Cost.pair
    (entry wa.snd.fst wb.fst.fst wa.snd.snd wb.snd.fst ?_ ?_ ?_ ?_)
    (entry wa.snd.fst wb.fst.snd wa.snd.snd wb.snd.snd ?_ ?_ ?_ ?_))).pad ?_
  all_goals first | omega | apply fit; intro x
  all_goals first | exact (ha x).1 | exact (ha x).2.1 | exact (ha x).2.2.1 | exact (ha x).2.2.2 |
            exact (hb x).1 | exact (hb x).2.1 | exact (hb x).2.2.1 | exact (hb x).2.2.2

theorem reduce (q : Poly) (hq : q.natDegree ≤ d) {a : U → Mat}
    (ha : Small d a) (wa : Cost l g (fun x => box (a x)) 0) :
    Cost l g (fun x => box ((a x).reduce q)) (4 * (d+1)^2) := by
  have entry {p : U → Poly} (wp : Cost l g p 0)
      (hp : ∀ x, Ironwood.Coding.Decode.Matrix.Fits (p x) 0 d) :=
    wp.remainder (fit hp) q hq
  exact ((Cost.pair
    ((entry wa.fst.fst (fun x => (ha x).1)).pair (entry wa.fst.snd (fun x => (ha x).2.1)))
    ((entry wa.snd.fst (fun x => (ha x).2.2.1)).pair (entry wa.snd.snd (fun x => (ha x).2.2.2)))
    ).pad (by omega))

theorem reduced (a : U → Mat) (q : Poly) (hq : q.natDegree = d) (pos : 0 < d) :
    Small d (fun x => (a x).reduce q) := by
  have entry (p : Poly) := (natDegree_mod_lt p (show q.natDegree ≠ 0 by omega)).le.trans hq.le
  intro x
  exact ⟨.inr (entry _),.inr (entry _),.inr (entry _),.inr (entry _)⟩

end Review.Solver
