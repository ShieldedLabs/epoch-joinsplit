module
public import Drift.Folding.Proofs.Projection
public import Drift.Binary.Proofs.Address
public import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-! Executable RSM3 leaf projection over field operations. The flat list order
is the same `Drift.Coding.index` used by the commitment hash. -/
@[expose] public section
namespace Ironwood.Verifier.Leaf
open Drift Binary Projection
variable {F : Type} [Field F] {b n : ℕ}

def pairs (xs : List F) (r : F) : List F :=
  List.ofFn fun i : Fin (xs.length / 2) =>
    let a := xs[2*i.val]
    let b := xs[2*i.val+1]
    a + r * (a + b)

def projectList (rs xs : List F) : F := ((rs.foldl pairs xs).head?).getD 0

def weight (rs : List F) : F := rs.foldl (fun w r => w * (1 + r)) 1

def reconstruct (rs : List F) (inverse y : F) (sent : List F) : List F :=
  (y + projectList rs (0 :: sent)) * inverse :: sent

def check [DecidableEq F] (rs : List F) (y : F) (sent : List F) : Option (List F) :=
  if sent.length + 1 ≠ 2 ^ rs.length ∨ 32 < sent.length + 1 ∨ weight rs = 0 then
    none
  else some (reconstruct rs (weight rs)⁻¹ y sent)

@[simp] theorem length_pairs (xs : List F) (r : F) :
    (pairs xs r).length = xs.length / 2 := List.length_ofFn

theorem get_pairs (xs : List F) (r : F) (k : ℕ) (h : k < (pairs xs r).length)
    (hk : 2*k+1 < xs.length) :
    (pairs xs r)[k] = xs[2*k] + r * (xs[2*k] + xs[2*k+1]) := by
  unfold pairs at *
  simp

noncomputable section

def lanes (x : Cube b F) : List F := List.ofFn fun j => x ((Drift.Coding.index b).symm j)

def draws : {n : ℕ} → Path F b n → List F
  | _, .start => []
  | _, .push p r => draws p ++ [r]

omit [Field F] in
@[simp] theorem length_lanes (x : Cube b F) : (lanes x).length = 2^b := List.length_ofFn

omit [Field F] in
theorem length_draws (p : Path F b n) : (draws p).length + n = b := by
  induction p with
  | start => simp [draws]
  | push _ _ ih => simp only [draws,List.length_append,List.length_singleton]; omega

omit [Field F] in
private theorem lane_at (x : Cube b F) (i : Bits b) (k : ℕ)
    (e : (Drift.Coding.index b i).val = k) (h : k < (lanes x).length) :
    (lanes x)[k] = x i := by
  subst k
  simp [lanes]

section
variable [CharP F 2]

theorem pairs_lanes (x : Cube (n+1) F) (r : F) :
    pairs (lanes x) r = lanes (fold r x) := by
  apply List.ext_getElem
  · simp [pow_succ]
  intro k hk hk'
  let i := (Drift.Coding.index n).symm ⟨k, by simpa using hk'⟩
  have pos (d : Bool) : (Drift.Coding.index _ (Fin.cons d i)).val =
      2*k + (if d then 1 else 0) := by simp [Address.cons_index,i]
  have bound : 2*k+1 < (lanes x).length := by rw [length_pairs] at hk; omega
  rw [get_pairs _ _ _ hk bound, lane_at x (Fin.cons false i) (2*k) (pos false),
    lane_at x (Fin.cons true i) (2*k+1) (pos true)]
  rw [lane_at _ i k (by simp [i])]
  simp only [fold,Pi.add_apply,Pi.smul_apply,smul_eq_mul,side,CharTwo.sub_eq_add]
  ring

theorem reduce_lanes (p : Path F b n) (x : Cube b F) :
    (draws p).foldl pairs (lanes x) = lanes (p.apply x) := by
  induction p with
  | start => rfl
  | push p r ih => rw [draws,List.foldl_append,ih,Path.apply,← pairs_lanes]; rfl

theorem weight_eq (p : Path F b n) : weight (draws p) = coefficient p := by
  unfold weight
  induction p with
  | start => rfl
  | push p r ih => simp [draws,List.foldl_append,ih,coefficient,CharTwo.sub_eq_add]

theorem project_eq (p : Path F b 0) (x : Cube b F) :
    projectList (draws p) (lanes x) = p.apply x Fin.elim0 := by
  rw [projectList,reduce_lanes,lanes]
  simp [List.ofFn_succ,Subsingleton.elim ((Drift.Coding.index 0).symm 0) Fin.elim0]

end

/-- Interpret the transmitted lanes in the order used by LaneCodec.layout. -/
def decode (b : ℕ) (sent : List F) : Sent F b :=
  fun i => ((0 :: sent)[(Drift.Coding.index b i.val).val]?).getD 0

private theorem index_zero : (Drift.Coding.index b (zero b)).val = 0 := by
  change (∑ j : Fin b, (finTwoEquiv.symm false).val * 2 ^ j.val) = 0
  simp [show (finTwoEquiv.symm false).val = 0 by rfl]

theorem fill_lanes (sent : List F) (h : sent.length + 1 = 2^b) (u : F) :
    lanes (fill (decode b sent) u) = u :: sent := by
  apply List.ext_getElem
  · simp [h]
  intro k hk hk'
  let j : Fin (2^b) := ⟨k,by simpa using hk⟩
  let i := (Drift.Coding.index b).symm j
  have pos : (Drift.Coding.index b i).val = k := by simp [i,j]
  rw [lane_at _ i k pos]
  by_cases z : i = zero b
  · have e := pos.symm.trans (z ▸ index_zero (b := b) : (Drift.Coding.index b i).val = 0)
    simp [fill,z,e]
  · have nz : k ≠ 0 := fun e => z ((Drift.Coding.index b).injective (Fin.ext
      (pos.trans (e.trans index_zero.symm))))
    simp only [fill,z,↓reduceDIte,decode,pos]
    cases k with
    | zero => contradiction
    | succ k => simp [List.getElem?_eq_getElem (show k < sent.length by simpa using hk')]

variable [CharP F 2]

theorem reconstruct_eq (p : Path F b 0) (y : F) (sent : List F)
    (size : sent.length + 1 = 2^b) :
    reconstruct (draws p) (coefficient p)⁻¹ y sent =
      lanes (restore p y (decode b sent)) := by
  rw [restore,fill_lanes sent size, reconstruct,← fill_lanes sent size 0, project_eq,
    CharTwo.sub_eq_add,div_eq_mul_inv]

theorem check_eq [DecidableEq F] (p : Path F b 0) (y : F) (sent : List F)
    (size : sent.length + 1 = 2^b) (fits : 2^b ≤ 32) :
    check (draws p) y sent = if coefficient p = 0 then none
      else some (lanes (restore p y (decode b sent))) := by
  have len : (draws p).length = b := by simpa using length_draws p
  simp [check,len,size,not_lt.mpr fits,weight_eq,reconstruct_eq p y sent size]

end
end Ironwood.Verifier.Leaf
