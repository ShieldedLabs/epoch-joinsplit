module
public import Ironwood.BinaryR1CS.Proofs.ToPacked
public import Drift.Coding.Proofs.Probes
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Ironwood.Inner
open Drift Binary Coding BinaryR1CS Finset
open scoped Classical BigOperators

variable {H F : Type} [Field F] {n s t : ℕ}

/-- The prefix need only separate binary tables, not arbitrary field tables. -/
structure Prefix (F : Type) [Field F] where
  point : Fin 7 → F
  separates : ∀ d : Cube 7 Bool, mle point (fun j => bit (d j)) = 0 → ∀ j, d j = false

abbrev High (F : Type) (s t : ℕ) := Point F s t

def full (P : Prefix F) (y : High F s t) :=
  Fin.append (Fin.append P.point y.2) y.1

theorem split_mle (a : Fin s → F) (b : Fin t → F) (d : Cube (s+t) F) :
    mle (Fin.append a b) d = ∑ j, basis b j * mle a (fun i => d (Fin.append i j)) := by
  unfold mle
  rw [← Fintype.sum_equiv (Fin.appendEquiv s t)
    (fun x => basis (Fin.append a b) (Fin.append x.1 x.2) * d (Fin.append x.1 x.2))
    _ (fun _ => rfl), Fintype.sum_prod_type, sum_comm]
  simp only [basis, Fin.prod_univ_add, Fin.append_left, Fin.append_right, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable (P : Prefix F) [Fintype F]

theorem friendly_prefix_prob_zero_le (d : Cube (7+s+t) Bool) (nz : ∃ i, d i = true) :
    chance (fun y : High F s t => mle (full P y) (fun i => bit (d i)) = 0) ≤
      ((t : ℝ) + s) / Fintype.card F := by
  let v : Table F s t := fun j i =>
    mle P.point (fun u => bit (d (Fin.append (Fin.append u i) j)))
  have ne : v ≠ 0 := by
    intro e
    obtain ⟨x,hx⟩ := nz
    obtain ⟨⟨a,j⟩,rfl⟩ := (Fin.appendEquiv (7+s) t).surjective x
    obtain ⟨⟨u,i⟩,rfl⟩ := (Fin.appendEquiv 7 s).surjective a
    have h := P.separates (fun b => d (Fin.append (Fin.append b i) j))
      (congrFun (congrFun e j) i) u
    exact Bool.noConfusion (hx.symm.trans h)
  simpa only [full,split_mle,Binary.eval,weight,v,mul_sum,mul_assoc] using
    (show chance (fun y : High F s t => Binary.eval y v = 0) ≤ _ from eval_zero v ne)

theorem copy_zero (d : Cube (7+s) Bool) (nz : ∃ i, d i = true) :
    chance (fun y : High F s t =>
      mle ((Fin.appendEquiv (7+s) t).symm (full P y)).1 (fun i => bit (d i)) = 0) ≤
      (s : ℝ) / Fintype.card F := by
  let v : Cube s F := fun i => mle P.point (fun u => bit (d (Fin.append u i)))
  have ne : v ≠ 0 := by
    intro e
    obtain ⟨x,hx⟩ := nz
    obtain ⟨⟨u,i⟩,rfl⟩ := (Fin.appendEquiv 7 s).surjective x
    exact Bool.noConfusion (hx.symm.trans
      (P.separates (fun b => d (Fin.append b i)) (congrFun e i) u))
  have port (y : High F s t) :
      ((Fin.appendEquiv (7+s) t).symm (full P y)).1 = Fin.append P.point y.2 :=
    congrArg Prod.fst ((Fin.appendEquiv (7+s) t).symm_apply_apply (Fin.append P.point y.2,y.1))
  simp only [port,split_mle]
  rw [chance_prod]
  simpa [chance,mle,v,expect_const univ_nonempty] using cube_zero v ne

private theorem subset {A : Type} [Fintype A] {U V : A → Prop} {c : ℝ}
    (h : chance V ≤ c) (imp : ∀ a, U a → V a) : chance U ≤ c := by
  unfold chance at *
  refine le_trans (expect_le_expect fun a _ => ?_) h
  split_ifs <;> grind

variable [CharP F 2] (I : Instance H n (7+s) t) (fixed : H → Bits n)

/-- Select a single violated constraint before sampling. No independence or
union bound between the two subdomains is used. -/
theorem packet_bound (h : H) (w : Bits n) :
    chance (fun y : High F s t =>
      ¬ statement I fixed h w ∧ weighted I fixed (h,full P y) w) ≤
      ((t : ℝ) + s) / Fintype.card F := by
  by_cases ok : ∀ i j, (parity w (I.a i j) && parity w (I.b i j)) = parity w (I.c i j)
  · by_cases copiesOK : ∀ i j, parity w (I.copy i j) = false
    · have no (y : High F s t) :
          ¬ (¬ statement I fixed h w ∧ weighted I fixed (h,full P y) w) :=
        fun bad => bad.1 ⟨bad.2.1,ok,copiesOK⟩
      simp only [chance, ite_eq_right (no _),expect_const univ_nonempty]
      positivity
    push Not at copiesOK
    obtain ⟨i,j,ne⟩ := copiesOK
    refine (subset (copy_zero (t := t) P (fun k => parity w (I.copy i k))
      ⟨j,by simpa using ne⟩) (fun _ bad => bad.2.2.2 i)).trans ?_
    exact div_le_div_of_nonneg_right (by simp) (by positivity)
  push Not at ok
  obtain ⟨i,j,ne⟩ := ok
  let d := fun k => (parity w (I.a i k) && parity w (I.b i k)) ^^ parity w (I.c i k)
  have xor (a b c : Bool) : (bit ((a && b) ^^ c) : F) = bit a * bit b + bit c := by
    cases a <;> cases b <;> cases c <;> simp [bit,CharTwo.add_self_eq_zero]
  apply subset (friendly_prefix_prob_zero_le (s := s) (t := t) P d ⟨j,by simp [d,ne]⟩)
  intro y bad
  simp only [d,xor]
  exact bad.2.2.1 i

end Ironwood.Inner
