import Privacy.Wire

/-! Where can a change of masks reach after the first eight folds? -/
noncomputable section
namespace Ironwood.Privacy.RS.Offline
open Concrete DriftLab.Binary Polynomial Ironwood.Commitment.Address Ironwood.Coding
open Mask (marked count even_slot odd_slot)
open scoped Classical
set_option synthInstance.maxSize 4096

private theorem prefixMarked (k i : ℕ) (hk : k < 13) (hi : i < count k) : marked k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have step : count (k+1) ≤ 2 * count k :=
      (show ∀ j : Fin 12, count (j.val+1) ≤ 2 * count j.val by decide +kernel) ⟨k,by omega⟩
    by_cases h : i%2 = 0
    · rw [show i = 2*(i/2) by omega,even_slot]
      exact ih _ (by omega) (by omega)
    · rw [show i = 2*(i/2)+1 by omega,odd_slot]
      omega

private def Within {m n : ℕ} (k : ℕ) (t : Layer m n) :=
  ∀ r i j, ¬marked k (flat i j) → t (scatter r) i j = 0

private theorem start : Within 13 Plan.start := by
  intro r i j h
  change (if _ : marked 13 (flat i j) then _ else (0 : F)) = 0
  exact dite_eq_right h

private theorem down {m n k : ℕ} {t : Layer m (n+1)}
    (h : Within (k+1) t) (hk : k < 13) (z : F) : Within k (Mask.folded z t) := by
  intro r i j off
  have left : ¬marked (k+1) (flat (Fin.cons false i) j) := by
    simpa only [pair, Bool.false_eq_true, ite_false, add_zero, even_slot] using off
  have right : ¬marked (k+1) (flat (Fin.cons true i) j) := by
    rw [pair,ite_eq_left rfl,odd_slot]
    exact fun e => off (prefixMarked k _ hk e)
  simp [Mask.folded,fold,side,h r _ _ left,h r _ _ right]

private theorem through {m b n k : ℕ} (r : Fin b → F) (d : ℕ)
    (hd : n+d ≤ b) (hk : k+d ≤ 13) {t : Layer m (n+d)} (h : Within (k+d) t) :
    Within k (reduce r n d hd t) := by
  induction d with
  | zero => exact h
  | succ d ih => exact ih (by omega) (by omega) (down (k := k+d) h hk _)

private theorem middle (p : Plan) : Within 9 p.middle := by
  intro r i j h
  exact through (n := 0) (k := 9) p.first.r 4 le_rfl le_rfl start r Fin.elim0
    (Fin.append i j) (fun e => h ((append i j) ▸ e))

private theorem last (p : Plan) : Within 5 p.last := by
  intro r i j h
  exact through (n := 0) (k := 5) p.second.r 4 le_rfl (by decide) (middle p) r Fin.elim0
    (Fin.append i j) (fun e => h ((append i j) ▸ e))

/-- Degree-ordered bases preserve every coefficient prefix. -/
def Ordered {s : Ironwood.Outer.Schedule} (c : Ironwood.Outer.RS.Code s F) : Prop :=
  ∀ (x : s.Column F) (d : ℕ), (∀ j, d < (index _ j).val → x j = 0) →
    (c.basis x).val.natDegree ≤ d

theorem additive_ordered {s : Ironwood.Outer.Schedule}
    (x : s.Position ↪ F) (fits : s.shape.m ≤ s.logN) :
    Ordered (Ironwood.Outer.RS.Additive.code x fits) := by
  intro a d ha
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  change (Ironwood.Outer.RS.Additive.expand x fits a).coeff n = 0
  simp only [Ironwood.Outer.RS.Additive.expand, LinearMap.coe_mk, AddHom.coe_mk,
    finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro b _
  by_cases h : d < (index _ b).val
  · rw [ha b h, zero_mul]
  · rw [coeff_eq_zero_of_natDegree_lt
      ((Ironwood.Outer.RS.Additive.degree x fits b).trans_lt (by omega)), mul_zero]

variable {s : Ironwood.Outer.Schedule}

def lane (c : Coins s) (t : Input s) (v : Ironwood.Composition.Word)
    (i : Fin (2^s.shape.depth)) : Polynomial F :=
  (c.code.basis (t v ((index _).symm i))).val

private theorem bounded {k d : ℕ} {t : Input s} {c : Coins s} (h : Within (k+1) t)
    (o : Ordered c.code) (a : Fin (2^s.shape.depth)) (odd : a.val % 2 = 1)
    (size : 2 * count k ≤ (d+1) * 2^s.shape.depth + a.val)
    (r : Masks) : (lane c t (scatter r) a).natDegree ≤ d := by
  apply o
  intro j hj
  apply h
  rw [flat,Equiv.apply_symm_apply]
  have le := Nat.add_le_add_right (Nat.mul_le_mul_right (2^s.shape.depth) hj) a.val
  have bound := size.trans le
  have even : 2 ∣ 2^s.shape.depth := by
    apply dvd_pow_self
    intro e
    have ha := a.isLt
    have u : 2^s.shape.depth = 1 := by rw [e,pow_zero]
    omega
  obtain ⟨b,hb⟩ := dvd_mul_of_dvd_right even (index _ j).val
  rw [show (index _ j).val * 2^s.shape.depth + a.val = 2*(b + a.val/2)+1 by omega,
    odd_slot]
  omega

/-- Verify the three reserved mask prefixes through both changes of stage. -/
structure Bases (p : Plan) : Prop where
  one : Ordered p.first.code
  two : Ordered p.second.code
  three : Ordered p.third.code

/-- Match the three encoders to the standard Recovery profile. -/
structure Encoders (p : Plan) : Prop where
  first : p.first.code = Ironwood.Outer.RS.primary
  second : p.second.code = Ironwood.Outer.RS.secondary
  third : p.third.code = Ironwood.Outer.RS.exitCode

theorem Encoders.ordered {p : Plan} (e : Encoders p) : Bases p :=
  ⟨e.first ▸ additive_ordered _ _, e.second ▸ additive_ordered _ _, e.third ▸ additive_ordered _ _⟩

variable {p : Plan}

/-- Three odd lanes in the first fold of each stage. -/
def smallLane (i : Fin 3) : Fin 16 := ⟨11 + 2*i.val,by omega⟩
def largeLane (i : Fin 3) : Fin 32 := ⟨27 + 2*i.val,by omega⟩

theorem Bases.first (o : Bases p) (r : Masks) (i : Fin 3) :
    (lane p.first Plan.start (scatter r) (smallLane i)).natDegree < 56 + 9 :=
  Nat.lt_succ_of_le (bounded start o.one (smallLane i)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide +kernel) r)

theorem Bases.second (o : Bases p) (r : Masks) (i : Fin 3) :
    (lane p.second p.middle (scatter r) (smallLane i)).natDegree < 38 + 27 :=
  Nat.lt_succ_of_le (bounded (middle p) o.two (smallLane i)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide +kernel) r)

theorem Bases.third (o : Bases p) (r : Masks) (i : Fin 3) :
    (lane p.third p.last (scatter r) (largeLane i)).natDegree < 11 + 6 :=
  Nat.lt_succ_of_le (bounded (last p) o.three (largeLane i)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide +kernel) r)

end Ironwood.Privacy.RS.Offline
