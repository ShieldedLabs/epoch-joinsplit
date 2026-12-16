import Proofs.Curve.Addition.Formula

/-! The finite-table double-add frame reconstructs the second chord slope
from its sum with the first slope. Both exceptional x-coordinate branches
are accounted for in the complete Pallas group law. -/
namespace RecoveryJoinSplit.DoubleAdd
open PointAddition
local instance : Fact baseModulus.Prime := ⟨Tangent.basePrime⟩
set_option maxRecDepth 8192

def inversePair (a b : F × F) := a.1=b.1 ∧ a.2≠b.2
instance (a b : F × F) : Decidable (inversePair a b) := inferInstanceAs (Decidable (_ ∧ ¬ _))

def output (a b : F × F) (first total : F) : F × F :=
  let r := formula a b first
  if a.2=0 then b else if inversePair a b then a else if r.1=a.1 then (0,0)
  else formula a r (total-first)

private theorem forgetInj : Function.Injective PallasGroup.forget := by
  intro a b e
  cases a <;> cases b <;> simp_all [PallasGroup.forget]
  exact Point.affine.inj e

private theorem nonfixed (p t : Point) (hp : p.onCurve) (ht : t.onCurve) (nt : t≠.identity) :
    p.add t≠p := by
  intro eqn
  let a := PallasGroup.lift p hp
  let b := PallasGroup.lift t ht
  have combined : a+b=a+0 := by
    apply forgetInj
    simp only [add_zero,PallasGroup.forget_add,a,b,PallasGroup.forget_lift,eqn]
  have bz : b=0 := add_left_cancel combined
  apply nt
  calc
    _ = PallasGroup.forget b := (PallasGroup.forget_lift t ht).symm
    _ = Point.identity := by rw [bz];rfl

private theorem recoverPoint {p : Point} (hp : p.onCurve) {x y : F} (y0 : y≠0)
    (eqn : coordinates p=(x,y)) : p=.affine x y := by
  cases p with
  | identity =>
    have hh : (0:F)=y := congrArg Prod.snd eqn
    exact (y0 hh.symm).elim
  | affine u v =>
    have hx : (u:F)=x := congrArg Prod.fst eqn
    have hy : (v:F)=y := congrArg Prod.snd eqn
    subst x;subst y;rfl

private theorem finiteResult {p : Point} (hp : p.onCurve) (h : p≠.identity) (r : F × F)
    (eqn : coordinates p=r) : r.2≠0 := by
  cases p with
  | identity => contradiction
  | affine u v =>
    rw [←eqn]
    exact PallasGroup.affine_y_ne_zero hp

private theorem nonvertical {a b : F × F} (nz : a.2≠0) : vertical a b ↔ inversePair a b := by
  simp only [vertical,inversePair,and_iff_left nz]

private theorem finiteSum {x y u v : F} {first total : F}
    (hp : (Point.affine x y).onCurve) (ht : (Point.affine u v).onCurve)
    (firstEq : ¬inversePair (x,y) (u,v) → first*denominator (x,y) (u,v)=numerator (x,y) (u,v))
    (secondEq : ¬inversePair (x,y) (u,v) → (formula (x,y) (u,v) first).1≠x →
      total*(x-(formula (x,y) (u,v) first).1)=y+y) :
    output (x,y) (u,v) first total = coordinates (((Point.affine x y).add (.affine u v)).add (.affine x y)) := by
  let a : F × F := (x,y)
  let b : F × F := (u,v)
  let p := Point.affine x y
  let t := Point.affine u v
  let r := formula a b first
  have ay : a.2≠0 := PallasGroup.affine_y_ne_zero hp
  have by' : b.2≠0 := PallasGroup.affine_y_ne_zero ht
  have an : a≠(0,0) := fun e => ay (congrArg Prod.snd e)
  have bn : b≠(0,0) := fun e => by' (congrArg Prod.snd e)
  have root := PointAddition.correct p t hp ht first (fun _ _ h => firstEq (mt (nonvertical ay).mpr h))
  change result a b first=coordinates (p.add t) at root
  change output a b first total=coordinates ((p.add t).add p)
  have cv := PallasGroup.add_onCurve p t hp ht
  by_cases vert : inversePair a b
  · rw [show output a b first total=a by simp [output,ay,vert]]
    simp only [result,ite_eq_right an,ite_eq_right bn,ite_eq_left ((nonvertical ay).mpr vert)] at root
    have id : p.add t=.identity := by
      cases ueq : p.add t with
      | identity => rfl
      | affine xx yy =>
        rw [ueq] at cv root
        exact (PallasGroup.affine_y_ne_zero cv (congrArg Prod.snd root).symm).elim
    rw [id]; rfl
  · have rootR : coordinates (p.add t)=r := by
      simpa only [result,ite_eq_right an,ite_eq_right bn,ite_eq_right (mt (nonvertical ay).mp vert),r] using root.symm
    have sumFinite : p.add t≠.identity := by
      intro h
      change (Point.affine x y).add (.affine u v)=.identity at h
      simp only [Point.add] at h
      split at h
      · rename_i z
        simp only [Bool.and_eq_true,decide_eq_true_eq] at z
        have sy : y≠v := by
          intro same
          have zy : (y:F)+v=0 := z.2
          rw [←same,←two_mul] at zy
          exact (mul_ne_zero (by decide : (2:F)≠0) ay) zy
        exact vert ⟨z.1,sy⟩
      · contradiction
    have ry := finiteResult cv sumFinite r rootR
    have rn : r≠(0,0) := fun e => ry (congrArg Prod.snd e)
    have neq : a≠r := by
      intro same
      have eqn : coordinates (p.add t)=a := rootR.trans same.symm
      exact nonfixed p t hp ht (by change Point.affine u v≠Point.identity; intro h; cases h) (recoverPoint cv ay eqn)
    rw [PallasGroup.add_comm (p.add t) p cv hp]
    let s := total-first
    have slope : slopeCheck a r s := by
      intro _ _ nonvert
      have dx : a.1≠r.1 := by
        intro hx
        have dy : a.2≠r.2 := fun hy => neq (Prod.ext hx hy)
        exact nonvert ((nonvertical ay).mpr ⟨hx,dy⟩)
      have law := secondEq vert (Ne.symm dx)
      change total*(x-r.1)=y+y at law
      simp only [denominator,numerator,ite_eq_right dx]
      change (total-first)*(r.1-x)=(first*(x-r.1)-y)-y
      linear_combination -law
    have final := PointAddition.correct p (p.add t) hp cv s (by rw [rootR]; exact slope)
    change result a (coordinates (p.add t)) s=coordinates (p.add (p.add t)) at final
    rw [rootR] at final
    apply Eq.trans _ final
    rw [output,ite_eq_right ay,ite_eq_right vert,result,ite_eq_right an,ite_eq_right rn]
    by_cases sameX : r.1=a.1
    · have dy : a.2≠r.2 := fun hy => neq (Prod.ext sameX.symm hy)
      exact (ite_eq_left sameX).trans (ite_eq_left ((nonvertical ay).mpr ⟨sameX.symm,dy⟩)).symm
    · have noVert : ¬vertical a r := fun h => sameX h.1.symm
      exact (ite_eq_right sameX).trans (ite_eq_right noVert).symm

theorem correct (p : Point) (u v first total : F) (hp : p.onCurve) (ht : (Point.affine u v).onCurve)
    (firstEq : (coordinates p).2≠0 → ¬inversePair (coordinates p) (u,v) →
      first*denominator (coordinates p) (u,v)=numerator (coordinates p) (u,v))
    (secondEq : (coordinates p).2≠0 → ¬inversePair (coordinates p) (u,v) →
      (formula (coordinates p) (u,v) first).1≠(coordinates p).1 →
      total*((coordinates p).1-(formula (coordinates p) (u,v) first).1)=(coordinates p).2+(coordinates p).2) :
    output (coordinates p) (u,v) first total=coordinates ((p.add (.affine u v)).add p) := by
  cases p with
  | identity => rfl
  | affine x y =>
    have hy := PallasGroup.affine_y_ne_zero hp
    exact finiteSum hp ht (firstEq hy) (secondEq hy)

end RecoveryJoinSplit.DoubleAdd
