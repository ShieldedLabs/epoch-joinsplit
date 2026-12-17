module
public import Ironwood.Inner.Completeness
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Ironwood.Inner
open DriftLab Finset Polynomial
open scoped Classical

variable {F J : Type} [Field F] [CharP F 2]

/-- A six-dimensional additive subspace and the seventh basis vector. -/
structure Grid (F : Type) [Field F] where
  lane : Fin 64 ↪ F
  zero : lane 0 = 0
  closed : ∀ i j, ∃ k, lane k = lane i + lane j
  shift : F
  outside : ∀ i, shift ≠ lane i

namespace Grid
abbrev Index := Fin 64 ⊕ Fin 64
variable (G : Grid F)

theorem distinct : Function.Injective
    (Sum.elim G.lane (fun i => G.shift + G.lane i) : Index → F) := by
  have dis (i j) : G.lane i ≠ G.shift + G.lane j := by
    intro eq
    obtain ⟨k,h⟩ := G.closed i j
    rw [eq,add_assoc,CharTwo.add_self_eq_zero,add_zero] at h
    exact G.outside k h.symm
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (G.lane.injective h)
  · exact (dis i j h).elim
  · exact (dis j i h.symm).elim
  · exact congrArg Sum.inr (G.lane.injective (add_left_cancel h))

def points : Index ↪ F :=
  ⟨Sum.elim G.lane (fun i => G.shift + G.lane i),G.distinct⟩

theorem closed_points (i j) : ∃ k, G.points k = G.points i + G.points j := by
  rcases i with i|i <;> rcases j with j|j <;> obtain ⟨k,h⟩ := G.closed i j
  · exact ⟨.inl k,h⟩
  · exact ⟨.inr k,by simp [points,h,add_left_comm]⟩
  · exact ⟨.inr k,by simp [points,h,add_assoc]⟩
  · exact ⟨.inl k,by simp [points,h,add_add_add_comm G.shift _ G.shift,CharTwo.add_self_eq_zero]⟩

/-- Omit the first point of the shifted coset. -/
def samples (lane : Fin 64 ↪ F) (shift : F) : Fin 64 ⊕ Fin 63 → F :=
  Sum.elim lane (fun i => shift + lane i.succ)

theorem distinct_samples : Function.Injective (samples G.lane G.shift) := by
  let e : (Fin 64 ⊕ Fin 63) ↪ Index :=
    ⟨Sum.elim Sum.inl (fun i => Sum.inr i.succ), by rintro (i|i) (j|j) h <;> simp_all⟩
  have eq : samples G.lane G.shift = G.points ∘ e := by funext i; cases i <;> rfl
  rw [eq]
  exact G.points.injective.comp e.injective

def nodes : LaneSkip.Nodes F := ⟨samples G.lane G.shift,G.distinct_samples⟩

variable [Fintype J] [DecidableEq J]
def denom (v : J ↪ F) (o : J) := ∏ j ∈ univ.erase o, v j

theorem weight (v : J ↪ F) (o : J) (zero : v o = 0)
    (cl : ∀ i j, ∃ k, v k = v i + v j) (i : J) :
    Lagrange.nodalWeight univ v i = (denom v o)⁻¹ := by
  unfold Lagrange.nodalWeight denom
  rw [prod_inv_distrib]
  congr 1
  choose f hf using cl i
  refine prod_bij (fun j _ => f j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_erase,mem_univ,and_true] at *
    intro e
    have h := hf j
    rw [e,zero] at h
    exact hj (v.injective (CharTwo.add_eq_zero.mp h.symm).symm)
  · intro a _ b _ e
    exact v.injective (add_left_cancel ((hf a).symm.trans ((congrArg v e).trans (hf b))))
  · intro j hj
    simp only [mem_erase,mem_univ,and_true] at *
    refine ⟨f j,?_,v.injective (by rw [hf,hf,← add_assoc,CharTwo.add_self_eq_zero,zero_add])⟩
    intro e
    have h := hf j
    rw [e] at h
    exact hj (v.injective (by rw [zero]; exact add_left_cancel (a := v i) (by rw [add_zero,← h])))
  · intro j _
    rw [hf,CharTwo.sub_eq_add]

def scale (v : J ↪ F) (o : J) (z : F) :=
  (∏ i, (z + v i)) * (denom v o)⁻¹

theorem barycentric (v : J ↪ F) (o : J) (zero : v o = 0)
    (cl : ∀ i j, ∃ k, v k = v i + v j) (i : J) (z : F) (h : z ≠ v i) :
    (Lagrange.basis univ v i).eval z = scale v o z * (z + v i)⁻¹ := by
  rw [Lagrange.eval_basis_not_at_node (mem_univ i) h,weight v o zero cl,
    Lagrange.eval_nodal,scale,mul_assoc]
  simp only [CharTwo.sub_eq_add]

theorem lane_replay (z : F) (h : ∀ i, z ≠ G.lane i) (v : Fin 64 → F) :
    (LaneSkip.extend G.nodes v).eval z =
      ∑ i, v i * (scale G.lane 0 z * (z + G.lane i)⁻¹) := by
  change (Lagrange.interpolate univ G.lane v).eval z = _
  simp only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,
    barycentric G.lane 0 G.zero G.closed _ z (h _)]

theorem sum_zero (p : F[X]) (deg : p.natDegree ≤ 126) :
    ∑ i, p.eval (G.points i) = 0 := by
  have eq := Lagrange.eq_interpolate (f := p) (s := univ) G.points.injective.injOn
    (degree_le_natDegree.trans_lt (by simp [Index]; exact_mod_cast (show p.natDegree < 128 by omega)))
  have c := congrArg (fun f : F[X] => f.coeff 127) eq
  let o : Index := .inl 0
  have w (i) : (Lagrange.basis univ G.points i).coeff 127 = (denom G.points o)⁻¹ := by
    have d : (Lagrange.basis univ G.points i).natDegree = 127 := by
      simpa [Index] using Lagrange.natDegree_basis G.points.injective.injOn (mem_univ i)
    rw [← d,← leadingCoeff,Lagrange.leadingCoeff_basis G.points.injective.injOn (mem_univ i)]
    simpa only [Lagrange.nodalWeight,prod_inv_distrib] using
      weight G.points o G.zero G.closed_points i
  simp only [coeff_eq_zero_of_natDegree_lt (show p.natDegree < 127 by omega),
    Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul,w,← sum_mul] at c
  have nz := Lagrange.nodalWeight_ne_zero G.points.injective.injOn (mem_univ o)
  rw [weight G.points o G.zero G.closed_points] at nz
  exact (mul_eq_zero.mp c.symm).resolve_right nz

theorem omitted (m : LaneSkip.Message F) :
    (LaneSkip.proposed G.nodes m).eval G.shift = ∑ i, m i := by
  let p := LaneSkip.proposed G.nodes m
  have deg : p.natDegree ≤ 126 := by
    apply natDegree_le_iff_degree_le.mpr
    exact (Lagrange.degree_interpolate_le _ G.nodes.injective.injOn).trans (by simp)
  have e := G.sum_zero p deg
  have a (i) : p.eval (G.points (.inl i)) = 0 := LaneSkip.proposed_zero G.nodes m i
  have b (i : Fin 63) : p.eval (G.points (.inr i.succ)) = m i :=
    Lagrange.eval_interpolate_at_node (s := univ) (v := G.nodes) (i := .inr i)
      (Sum.elim (fun _ => 0) m) G.nodes.injective.injOn (mem_univ _)
  rw [Fintype.sum_sum_type,Fin.sum_univ_succ (f := fun i => p.eval (G.points (.inr i)))] at e
  have z : G.points (.inr 0) = G.shift := by simp [points,G.zero]
  simp only [a,b,z,sum_const_zero,zero_add] at e
  exact CharTwo.add_eq_zero.mp e

def beta (z : F) (i : Fin 63) :=
  (Lagrange.basis univ G.points (.inr i.succ)).eval z +
  (Lagrange.basis univ G.points (.inr 0)).eval z

theorem off_grid (z : F) (h : ∀ i, z ≠ G.points i) (i : Fin 63) :
    G.beta z i = scale G.points (.inl 0) z *
      ((z + G.points (.inr i.succ))⁻¹ + (z + G.points (.inr 0))⁻¹) := by
  simp only [beta,barycentric G.points (.inl 0) G.zero G.closed_points _ z (h _),mul_add]

theorem on_coset (j : Fin 64) (i : Fin 63) :
    G.beta (G.points (.inr j)) i = if j = 0 ∨ j = i.succ then 1 else 0 := by
  have e (a : Fin 64) : (Lagrange.basis univ G.points (.inr a)).eval (G.points (.inr j)) =
      if j = a then 1 else 0 := by
    split
    · subst a; exact Lagrange.eval_basis_self G.points.injective.injOn (mem_univ _)
    · exact Lagrange.eval_basis_of_ne (by simp; grind) (mem_univ _)
  simp only [beta,e]
  split_ifs <;> simp_all; grind

theorem skip_replay (m : LaneSkip.Message F) (z : F) :
    (LaneSkip.proposed G.nodes m).eval z = ∑ i, G.beta z i * m i := by
  let p := LaneSkip.proposed G.nodes m
  have deg : p.natDegree ≤ 126 := by
    apply natDegree_le_iff_degree_le.mpr
    exact (Lagrange.degree_interpolate_le _ G.nodes.injective.injOn).trans (by simp)
  have eq := Lagrange.eq_interpolate (f := p) (s := univ) G.points.injective.injOn
    (degree_le_natDegree.trans_lt (by simp [Index]; exact_mod_cast (show p.natDegree < 128 by omega)))
  have a (i) : p.eval (G.points (.inl i)) = 0 := LaneSkip.proposed_zero G.nodes m i
  have b (i : Fin 63) : p.eval (G.points (.inr i.succ)) = m i :=
    Lagrange.eval_interpolate_at_node (s := univ) (v := G.nodes) (i := .inr i)
      (Sum.elim (fun _ => 0) m) G.nodes.injective.injOn (mem_univ _)
  have c : p.eval (G.points (.inr 0)) = ∑ i, m i := by
    rw [show G.points (.inr 0) = G.shift by simp [points,G.zero]]
    exact G.omitted m
  change p.eval z = _
  rw [eq,Lagrange.interpolate_apply,eval_finsetSum,Fintype.sum_sum_type]
  simp only [eval_mul,eval_C,a,zero_mul,sum_const_zero,zero_add]
  rw [Fin.sum_univ_succ]
  simp only [b,c,beta,add_mul,sum_add_distrib,sum_mul]
  rw [add_comm]
  congr 1 <;> exact sum_congr rfl fun _ _ => mul_comm _ _

end Grid
end Ironwood.Inner
