import Proofs.Curve.VariableBase.Loop.AddGates

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourAdd
open PoseidonProof
open RecoveryJoinSplit (Point)
open RecoveryJoinSplit.PointAddition (coordinates numerator denominator formula)
open RecoveryJoinSplit.DoubleAdd (inversePair)
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩

abbrev Pair := F×F

def vertical (a b : Pair) := b.2≠0 ∧ inversePair a b
instance (a b : Pair) : Decidable (vertical a b) := inferInstanceAs (Decidable (_ ∧ _))

def firstInput (a b : Pair) (s : F) := if b.2=0 then a.1 else s
def rx (a b : Pair) (s : F) := if b.2=0 then a.1 else (s*s-a.1)-b.1
def sameR (a b : Pair) (s : F) := b.2≠0 ∧ rx a b s=a.1
instance (a b : Pair) (s : F) : Decidable (sameR a b s) := inferInstanceAs (Decidable (_ ∧ _))
def tangentNum (x : F) := x*x+(x*x+x*x)
def nextSlope (b : Pair) (s t : F) := t-(if b.2=0 then 0 else s)

def affineResult (a b : Pair) (s t : F) : Pair :=
  let d := nextSlope b s t
  let x := d*d-rx a b s-a.1
  (x,d*(a.1-x)-a.2)

def result (a b : Pair) (s t : F) : Pair :=
  if a.2=0 then b else if vertical a b then a else if sameR a b s then (0,0) else affineResult a b s t

def firstEquation (a b : Pair) (s : F) := b.2≠0 → a.2≠0 → ¬vertical a b →
    s*denominator a b=numerator a b

def secondEquation (a b : Pair) (s t : F) :=
  a.2≠0 → ¬vertical a b → ¬sameR a b s →
    t*(if b.2=0 then a.2+a.2 else a.1-rx a b s)=
      (if b.2=0 then tangentNum a.1 else a.2+a.2)

theorem correct (p q : Point) (hp : p.onCurve) (hq : q.onCurve) {s t : F}
    (first : firstEquation (coordinates p) (coordinates q) s)
    (second : secondEquation (coordinates p) (coordinates q) s t) :
    result (coordinates p) (coordinates q) s t=coordinates ((p.add q).add p) := by
  let a := coordinates p
  change result a (coordinates q) s t=_
  cases q with
  | identity =>
    change secondEquation a (0,0) s t at second
    have law : t*(a.2+a.2)=tangentNum a.1 := by
      by_cases h : a.2=0
      · have z : a=(0,0) := by
          cases p with
          | identity => rfl
          | affine x y => exact (RecoveryJoinSplit.PallasGroup.affine_y_ne_zero hp h).elim
        rw [z];simp [tangentNum]
      · have eqn := second h (by simp [vertical]) (by simp [sameR])
        simpa using eqn
    have doubled := Doubling.tangent p t a.1 a.2 rfl law
    have finish : result a (coordinates .identity) s t =
        (if a.2=0 then (0,0) else let x := t*t-(a.1+a.1); (x,t*(a.1-x)-a.2)) := by
      unfold result vertical sameR affineResult nextSlope rx
      simp [coordinates,show t*t-a.1-a.1=t*t-(a.1+a.1) by ring]
    rw [finish,doubled]
    cases p <;> rfl
  | affine u v =>
    have finite : (v:F)≠0 := RecoveryJoinSplit.PallasGroup.affine_y_ne_zero hq
    let b : Pair := (u,v)
    have vn : b.2≠0 := finite
    have x : rx a b s=(formula a b s).1 := by simp [rx,formula,vn]
    change firstEquation a b s at first
    change secondEquation a b s t at second
    have e1 : a.2≠0 → ¬inversePair a b → s*denominator a b=numerator a b := by
      intro hy hv;exact first vn hy (fun bad => hv bad.2)
    have e2 : a.2≠0 → ¬inversePair a b → (formula a b s).1≠a.1 →
        t*(a.1-(formula a b s).1)=a.2+a.2 := by
      intro hy hv hx
      have h := second hy (fun bad => hv bad.2) (fun bad => hx (x.symm.trans bad.2))
      simpa only [ite_eq_right vn,x] using h
    have law := RecoveryJoinSplit.DoubleAdd.correct p u v s t hp hq e1 e2
    have formulaEq : affineResult a b s t=formula a (formula a b s) (t-s) := by
      simp only [affineResult,nextSlope,ite_eq_right vn,x,formula]
      congr 1 <;> ring
    change result a b s t=_
    rw [←law]
    change result a b s t=RecoveryJoinSplit.DoubleAdd.output a b s t
    simp only [result,vertical,and_iff_right vn,sameR,x,RecoveryJoinSplit.DoubleAdd.output,formulaEq]

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourAdd
