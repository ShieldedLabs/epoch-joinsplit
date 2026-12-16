module
public import Ironwood.Inner.Sumcheck
public import Ironwood.Inner.Skip
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Ironwood.Inner.SC
open DriftLab Binary Sumcheck Finset Polynomial
open scoped Classical

variable {H W E F : Type} [Field F] {n b : ℕ}

theorem slope_coeff (a b c : Cube (n+1) F) (i : Bits n) :
    (line a i * line b i + line c i).coeff 2 =
    (side true a i - side false a i) * (side true b i - side false b i) := by
  have h (x y u v : F) :
      (C x + C y * X) * (C u + C v * X) =
        C (x*u) + C (x*v+y*u) * X + C (y*v) * X^2 := by
    simp only [map_mul,map_add]
    ring
  unfold line
  rw [h]
  simp only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
  simp

variable (src : Source H W F b) (replies : E → Type)
  (o : ∀ q, Sumcheck.Answer (H := H) (F := F) (b := b) replies q)

theorem from_columns [CharP F 2] (x : State H F b (n+1)) (w : W) (ok : holds src x w) :
    let t := (src.tables x.handle w).atPath x.path
    let q := ∑ i, basis (Fin.tail x.y) i *
      ((side true t.a i + side false t.a i) * (side true t.b i + side false t.b i))
    let v := (src.tables x.handle w).atPath (x.path.push (if x.y 0 = 1 then 0 else 1))
    let g := actual src x w
    fromSums (x.y 0) x.target (x.scale * v.sum (Fin.tail x.y)) (x.scale*q) =
      (g.coeff 1,g.coeff 2) := by
  intro t q v g
  have dg : g.natDegree ≤ 2 := by
    unfold g
    rw [ok.1.1]
    exact (degrees src (x,0,0)).2
  have cq : g.coeff 2 = x.scale*q := by
    simp only [g,actual,coeff_C_mul,finsetSum_coeff,slope_coeff,CharTwo.sub_eq_add,t,q]
  rw [← cq,← from_sums g dg (x.y 0) x.target (endpoints_of_holds src x w ok)]
  simp only [g,v,actual_eval]
  split <;> rfl

def point : (n : ℕ) → Coins F n → Fin n → F
  | 0,_ => Fin.elim0
  | n+1,((_,z),zs) => Fin.cons z (point n zs)

theorem fold_mle (z : F) (p : Fin n → F) (t : Cube (n+1) F) :
    Coding.mle p (Binary.fold z t) = Coding.mle (Fin.cons z p) t := by
  unfold Coding.mle
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Bool)
    (fun x => basis (Fin.cons z p) (Fin.cons x.1 x.2) * t (Fin.cons x.1 x.2))
    _ (fun _ => rfl),Fintype.sum_prod_type,Fintype.sum_bool,add_comm,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp [Binary.fold,side,basis,Fin.prod_univ_succ]
  ring

theorem terminal_mle (n : ℕ) (x : State H F b n) (m : Messages (Message F) n) (d : Cube b F) :
    let last := run o ((rounds src replies n).reduce x m)
    last.path.apply d default =
      Coding.mle (point n (coins replies o n x m)) (x.path.apply d) := by
  induction n with
  | zero =>
    change x.path.apply d default = _
    simp only [Coding.mle,basis,Fintype.sum_unique,
      Fin.prod_univ_zero,one_mul]
    congr!
  | succ n ih =>
    obtain ⟨m,ms⟩ := m
    let z := o (.step n (x,m))
    let y := advance (x,m) z
    change (run o ((rounds src replies n).reduce y ms)).path.apply d default = _
    rw [ih]
    exact fold_mle z.val (point n (coins replies o n y ms)) (x.path.apply d)

end Ironwood.Inner.SC
