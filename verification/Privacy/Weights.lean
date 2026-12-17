import Privacy.Entries
import Privacy.Install

/-! At a fixed fold, erase just the selected public weights. Their
contribution propagates along even branches. Projecting on a corrected
direction recovers exactly one selected weight times the common gain. -/
noncomputable section
namespace Ironwood.Privacy.RS.Query
open Fold Crossing
open Concrete (Plan)
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace Block
variable {n : ℕ} {i : Fin 13} (b : Block n i) (z : Draws n)

private theorem clean (l j : Fin (recovery i).free) :
    direction i b.corrections l (lead i j) = if j = l then 1 else 0 :=
  ((recovery i).directions (valid i) b.corrections).clean j l

private theorem contribution (p : Plan) (j : Fin 2) (a : Fin (recovery i).prefixSize) :
    let diff := Draws.weights z - Draws.weights (b.erased z)
    state p diff i.val (2*a.val+j.val) = gain i p * diff (pair i (j,a)) := by
  let diff := Draws.weights z - Draws.weights (b.erased z)
  have supported (k) (nz : initial diff k ≠ 0) : 2^i.val ∣ k := by
    rw [show diff = _ from b.difference z] at nz
    obtain ⟨t,ht⟩ := support (pivots i) _ nz
    change (Mask.Weights.order (pair i (t.1,lead i t.2))).val.val = k at ht
    rw [← ht,slot_pair]
    exact dvd_mul_left _ _
  dsimp only
  rw [sparse p _ _ supported le_rfl,← show (Mask.Weights.order (pair i (j,a))).val.val =
    (2*a.val+j.val)*2^i.val from slot_pair i (j,a), initial_slot]
  rfl

theorem project (p : Plan) (j : Fin 2) (l : Fin (recovery i).free) :
    let diff := Draws.weights z - Draws.weights (b.erased z)
    (∑ a, state p diff i.val (2*a.val+j.val) * direction i b.corrections l a) =
      gain i p * Draws.weights z (pivots i (j,l)) := by
  dsimp only
  rw [Finset.sum_eq_single (lead i l)]
  · rw [b.contribution z p j (lead i l), b.clean, ite_eq_left rfl,mul_one,b.difference]
    exact congrArg (gain i p * ·) ((pivots i).injective.extend_apply _ _ (j,l))
  · intro a _ ne
    rw [b.contribution z p j a,b.difference]
    by_cases h : pair i (j,a) ∈ Set.range (pivots i)
    · obtain ⟨⟨k,t⟩,ht⟩ := h
      have e : (k,lead i t) = (j,a) := (pair i).injective ht
      have eq : lead i t = a := congrArg Prod.snd e
      have d : t ≠ l := fun h => ne (eq.symm.trans (congrArg (lead i) h))
      rw [← eq,b.clean,ite_eq_right d,mul_zero]
    · rw [Function.extend_apply' _ _ _ h]
      simp
  · simp

/-- Evaluate one side of the current coefficient word on a free
direction, before division by the common multiplier. -/
def response (p : Plan) (j : Fin 2) (l : Fin (recovery i).free) :=
  ∑ a : Fin (recovery i).prefixSize,
    (round i p).2 (2*a.val+j.val) * direction i b.corrections l a

private theorem response_diff (p : Plan) (α : F) (j : Fin 2) (l : Fin (recovery i).free) :
    b.response (install p α (Draws.weights z)) j l -
      b.response (install p α (Draws.weights (b.erased z))) j l =
      α * (gain i p * Draws.weights z (pivots i (j,l))) := by
  rw [← b.project z p j l,response,response,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have lim : 2*a.val+j.val < 2*(recovery i).prefixSize := by omega
  rw [coefficient _ _ _ _ _ lim,coefficient _ _ _ _ _ lim]
  have sub (v w : Masks) (k : ℕ) :
      state p (v-w) i.val k = state p v i.val k - state p w i.val k :=
    congrFun (map_sub (layerMap p i.val) v w) k
  rw [sub]
  ring

theorem normalized (base : Input n → Plan) (j : Fin 2) (l : Fin (recovery i).free)
    (alpha : Draws.alpha z ≠ 0) {claim : Concrete.Claim}
    (eq : Offline.Equations (prepare base z) claim) :
    b.system (b.inputs (prepare base) z) (Fin.natAdd (recovery i).probes j) l =
      b.response (prepare base z) j l / (Draws.alpha z * gain i (prepare base z)) := by
  rw [onWeights]
  have bg (t : Draws n) : b.background (prepare base) t (finProdFinEquiv (j,l)) =
      b.response (prepare base t) j l / (Draws.alpha t * gain i (prepare base t)) := by
    simp only [background,Equiv.symm_apply_apply,response]
  have g : gain i (prepare base z) ≠ 0 := scale_ne eq i.isLt.le
  rw [bg,prepare,prepare,b.ordinary_erased,b.alpha_erased,gain_install,gain_install]
  rw [prepare,gain_install] at g
  have d := b.response_diff z (base (Draws.ordinary z)) (Draws.alpha z) j l
  field_simp
  linear_combination -d

/-- Evaluate the odd prefix at the retained suffix coordinates.
The omitted higher coefficients are zero. -/
def probe (v : Fin (recovery i).prefixSize → F) (j : Fin (recovery i).probes) :=
  reading (fun u =>
    if h : (Ironwood.Coding.index (recovery i).bits u).val < (recovery i).prefixSize
    then v ⟨_,h⟩ else 0) (b.point z j)

open Ironwood.Coding in
theorem probe_direction (plan : Draws n → Plan)
    (j : Fin (recovery i).probes) (l : Fin (recovery i).free) :
    b.probe z (direction i b.corrections l) j =
      b.system (b.inputs plan z) (Fin.castAdd 2 j) l := by
  rw [onPoints,probe]
  congr 1
  funext u
  let s := recovery i
  let w := s.directions (valid i) b.corrections
  split
  · rename_i h
    have e : (fun k : Fin s.bits => (index s.bits u).val.testBit k.val) = u := by
      apply (index s.bits).injective
      exact Fin.ext (binary (index s.bits u).isLt)
    exact congrArg (w.coeff l) e
  · rename_i h
    symm
    by_contra nz
    have le : (index s.bits u).val ≤ (index s.bits (s.pivot l)).val := (w.high l).2 u nz
    rw [pivot_index _ (valid i)] at le
    exact h (le.trans_lt (((valid i).2.2.2.2.2.2.1 l).2.1))

/-- For fixed exit and odd prefix v, normalize the projected OOD and
the two sumcheck readings. No erased tape or rank test appears here. -/
def residual (p : Plan) (v : Fin (recovery i).prefixSize → F) :
    Fin (recovery i).forms → F :=
  fun a => Sum.elim (b.probe z v)
    (fun j : Fin 2 => (∑ k, (round i p).2 (2*k.val + j.val) * v k) /
      (Draws.alpha z * gain i p)) (finSumFinEquiv.symm a)

theorem residual_direction (base : Input n → Plan) (alpha : Draws.alpha z ≠ 0)
    {claim : Concrete.Claim} (eq : Offline.Equations (prepare base z) claim)
    (l : Fin (recovery i).free) :
    b.residual z (prepare base z) (direction i b.corrections l) =
      fun j => b.system (b.inputs (prepare base) z) j l := by
  funext j
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := (recovery i).probes) (n := 2)).surjective j
  simp only [residual,Equiv.symm_apply_apply]
  cases j with
  | inl a => exact b.probe_direction z (prepare base) a l
  | inr a => exact (b.normalized z base a l alpha eq).symm

end Block
end Ironwood.Privacy.RS.Query
