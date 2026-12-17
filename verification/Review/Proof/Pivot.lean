import Review.Proof.Matrix

noncomputable section
namespace Review.Solver
open Ironwood Ironwood.Coding.Decode Polynomial
open scoped Classical
variable {U : Type} {l : U → Commitment.History} {g : Bank U} {n m k : ℕ}

private theorem select {p : U → Prop} {a b : U → Change F} [DecidablePred p]
    (hp : Cost l g p n) (ha : Cost l g (fun x => output (a x)) m)
    (hb : Cost l g (fun x => output (b x)) k)
    (sa : Small 1 (fun x => (a x).mat)) (sb : Small 1 (fun x => (b x).mat)) :
    Cost l g (fun x => output (if p x then a x else b x)) (6*(n+m+k+2)) := by
  have r := (((hp.choosePoly ha.fst.fst.fst hb.fst.fst.fst
    (fit fun x => (sa x).1) (fit fun x => (sb x).1)).pair
    (hp.choosePoly ha.fst.fst.snd hb.fst.fst.snd
    (fit fun x => (sa x).2.1) (fit fun x => (sb x).2.1))).pair
    ((hp.choosePoly ha.fst.snd.fst hb.fst.snd.fst
    (fit fun x => (sa x).2.2.1) (fit fun x => (sb x).2.2.1)).pair
    (hp.choosePoly ha.fst.snd.snd hb.fst.snd.snd
    (fit fun x => (sa x).2.2.2) (fit fun x => (sb x).2.2.2)))).pair
    ((hp.choose ha.snd.fst hb.snd.fst .count).pair (hp.choose ha.snd.snd hb.snd.snd .count))
  refine (r.pad (show _ ≤ 6*(n+m+k+2) by omega)).rewrite ?_
  intro x
  split <;> rfl

abbrev Short (w : U → Weights) (d : ℕ) := ∀ x, (w x).1 + (w x).2 + d < 2^32

theorem leaf (i : F) {keep : U → Prop} [DecidablePred keep]
    {a : U → Mat} {w : U → Weights} {y : U → F}
    (ha : Small 1 a) (hw : Short w 1)
    (ca : Cost l g (fun x => box (a x)) 0) (cw : Cost l g w 0)
    (ck : Cost l g keep 0) (cy : Cost l g y 0) :
    Cost l g (fun x => output (if keep x then
        Change.pivot i ((a x).test i (y x)) (w x) else ⟨.unit,w x⟩)) 30000 := by
  let e := fun x => (a x).test i (y x)
  have v : Cost l g (fun x => (e x).1) 6 :=
    (ca.fst.fst.eval i (fit fun x => (ha x).1)).sub
      (cy.mul (ca.fst.snd.eval i (fit fun x => (ha x).2.1)))
  have u : Cost l g (fun x => (e x).2) 6 :=
    (ca.snd.fst.eval i (fit fun x => (ha x).2.2.1)).sub
      (cy.mul (ca.snd.snd.eval i (fit fun x => (ha x).2.2.2)))
  have h (x : U) : (w x).1 < 2^32 ∧ (w x).2 < 2^32 := by have := hw x; omega
  have left := cw.fst.succ fun x => (h x).1
  have right := cw.snd.succ fun x => (h x).2
  have vz := v.eq (.fixed 0)
  have uz := u.eq (.fixed 0)
  have test : Cost l g (fun x => (e x).2 = 0 ∨ (e x).1 ≠ 0 ∧ (w x).1 ≤ (w x).2) 21 := by
    refine ((uz.neg.and ((vz.neg.and (cw.fst.le cw.snd h)).neg)).neg.pad (by decide)).rewrite ?_
    intro x
    apply propext
    tauto
  have c : Cost l g (fun x => C (-(e x).1)) 8 :=
    ((Cost.fixed 0).sub v).constPoly.rewrite fun x => by simp
  have d : Cost l g (fun x => C (-(e x).2)) 8 :=
    ((Cost.fixed 0).sub u).constPoly.rewrite fun x => by simp
  let idle := fun x => (⟨.unit,w x⟩ : Change F)
  have stop : Cost l g (fun x => output (idle x)) 0 := (Cost.fixed (box .unit)).pair cw
  let b := fun x => (⟨⟨X-C i,0,C (-(e x).2),C (e x).1⟩,((w x).1+1,(w x).2)⟩ : Change F)
  let r := fun x => (⟨⟨C (e x).2,C (-(e x).1),0,X-C i⟩,((w x).1,(w x).2+1)⟩ : Change F)
  have hb : Cost l g (fun x => output (b x)) 16 :=
    ((Cost.fixed (X-C i,0)).pair (d.pair v.constPoly)).pair (left.pair cw.snd)
  have hr : Cost l g (fun x => output (r x)) 16 :=
    ((u.constPoly.pair c).pair (.fixed (0,X-C i))).pair (cw.fst.pair right)
  have base : Small 1 (fun x => (idle x).mat) := by
    intro x
    simp [idle,Ironwood.Coding.Decode.Matrix.unit,Ironwood.Coding.Decode.Matrix.Bounded,
      Ironwood.Coding.Decode.Matrix.Fits]
  have smallB : Small 1 (fun x => (b x).mat) := by
    intro x
    simp [b,Ironwood.Coding.Decode.Matrix.Bounded,Ironwood.Coding.Decode.Matrix.Fits]
  have smallR : Small 1 (fun x => (r x).mat) := by
    intro x
    simp [r,Ironwood.Coding.Decode.Matrix.Bounded,Ironwood.Coding.Decode.Matrix.Fits]
  have choose {a b : U → Change F} {p : U → Prop} [DecidablePred p]
      (sa : Small 1 (fun x => (a x).mat)) (sb : Small 1 (fun x => (b x).mat)) :
      Small 1 (fun x => (if p x then a x else b x).mat) := by
    intro x
    dsimp only
    split
    · exact sa x
    · exact sb x
  have pivot := select test hb hr smallB smallR
  have branch := select (vz.and uz) stop pivot base (choose smallB smallR)
  exact (select ck branch stop (choose base (choose smallB smallR)) base).pad (by decide)

end Review.Solver
