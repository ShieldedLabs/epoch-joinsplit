import Privacy.Interpolation
import Privacy.Lift

/-! Separate the position test from the field draws. In each lane first
interpolate the new openings. Only the low part of the unreserved lanes
is needed to absorb the inherited readings. -/
noncomputable section
namespace Ironwood.Privacy.RS.Query.Fold
open Offline Concrete Ironwood.Coding
open scoped Classical
set_option maxRecDepth 4096

def stage (i : Fin 13) := if i.val < 4 then S₁ else if i.val < 8 then S₂ else S₃

variable (i : Fin 13)

abbrev Lanes := Fin (recovery i).width
abbrev extra := (recovery i).prefixSize / (recovery i).width - (stage i).queries
abbrev Height := (stage i).queries + extra i
abbrev Grid := Lanes i → Fin (Height i) → F

theorem dimensions :
    0 < (stage i).queries ∧ (stage i).queries ≤ (recovery i).low ∧
    Height i ≤ 2^(stage i).shape.m ∧
    Height i * (recovery i).width = (recovery i).prefixSize := by
  fin_cases i <;> decide +kernel

def addressOf : Fin (Height i) × Lanes i ≃ Fin (recovery i).prefixSize :=
  finProdFinEquiv.trans (finCongr (dimensions i).2.2.2)

variable {i} (c : Sites (stage i))

def openings (x : Grid i) (l : Lanes i) :=
  fun j => c.code.encode (padded (x l)) (c.sample j)

def Low (x : Grid i) : Prop :=
  ∀ l j, (recovery i).lanes ≤ l.val ∨ (recovery i).low ≤ j.val → x l j = 0

variable {u : ℕ} (old : Grid i →ₗ[F] (Fin u → F))

/-- The position checker tests only the inherited readings on low
polynomials vanishing at the new openings. No OOD points or weights. -/
def PositionTest : Prop :=
  ∀ y, ∃ x : Grid i, Low x ∧ openings c x = 0 ∧ old x = y

theorem openings_add (x y : Grid i) : openings c (x+y) = openings c x + openings c y := by
  funext l j
  simp [openings,padded_add]

/-- The low correction can reproduce the inherited readings of any free
column without changing a reserved lane. -/
theorem compensate (order : Ordered c.code) (test : PositionTest c old)
    (x : Grid i) (free : ∀ l, (recovery i).lanes ≤ l.val → x l = 0) :
    ∃ z, Low z ∧ openings c (x+z) = 0 ∧ old (x+z) = 0 := by
  obtain ⟨pos,lo,fit,_⟩ := dimensions i
  have solve (l : Lanes i) : ∃ a : Fin (Height i) → F,
      (readings c (extra i) a).1 = -openings c x l ∧
      ∀ j : Fin (Height i), (recovery i).lanes ≤ l.val ∨ (recovery i).low ≤ j.val → a j = 0 := by
    by_cases h : (recovery i).lanes ≤ l.val
    · refine ⟨0,?_,by simp⟩
      have z : padded (s := stage i) (0 : Fin (Height i) → F) = 0 := by
        funext j
        simp [padded]
      funext j
      simp [openings,readings,free l h,z]
    obtain ⟨a,ha,small⟩ := low_openings c order pos (Nat.le_add_right _ (extra i)) fit
      (-openings c x l)
    exact ⟨a,funext ha,fun j hj => small j (lo.trans (hj.resolve_left h))⟩
  choose a eq low using solve
  obtain ⟨b,hb,zero,cancel⟩ := test (-old (x+a))
  have ha : openings c a = -openings c x := funext eq
  refine ⟨a+b,fun l j h => by simp [low l j h,hb l j h],?_,?_⟩
  · rw [← add_assoc,openings_add,zero,openings_add,ha,add_neg_cancel,zero_add]
  · rw [← add_assoc,map_add,cancel,add_neg_cancel]

/-- Set the opening values on every lane, the high coefficients of
the reserved lanes and the inherited readings simultaneously. -/
theorem direct (order : Ordered c.code) (test : PositionTest c old)
    (y : Lanes i → Fin (stage i).queries → F)
    (tail : Lanes i → Fin (extra i) → F) (target : Fin u → F) :
    ∃ x, openings c x = y ∧ old x = target ∧
      ∀ l, (recovery i).lanes ≤ l.val → (readings c (extra i) (x l)).2 = tail l := by
  obtain ⟨pos,_,fits,_⟩ := dimensions i
  choose x hx using fun l => (interpolate c order pos fits).surjective (y l, tail l)
  obtain ⟨a,low,zero,ha⟩ := test (target - old x)
  have eq : openings c x = y := funext fun l => congrArg Prod.fst (hx l)
  refine ⟨x+a,by rw [openings_add,zero,eq,add_zero],by rw [map_add,ha,add_sub_cancel],?_⟩
  intro l h
  have silent : a l = 0 := funext fun j => low l j (Or.inl h)
  rw [Pi.add_apply,silent,add_zero,hx]

def grid (i : Fin 13) (x : Fin (recovery i).prefixSize → F) : Grid i :=
  fun l j => x (addressOf i (j,l))

private theorem address_val (l : Lanes i) (j : Fin (Height i)) :
    (addressOf i (j,l)).val = l.val + (recovery i).width * j.val := rfl

private theorem large_iff (l : Lanes i) (j : Fin (Height i)) :
    (recovery i).cutoff ≤ (addressOf i (j,l)).val ↔ (recovery i).low ≤ j.val := by
  rw [address_val,cutoff,Nat.mul_comm (recovery i).low]
  constructor
  · intro h
    by_contra! lt
    have b := Nat.mul_le_mul_left (recovery i).width lt
    rw [Nat.mul_succ] at b
    omega
  · exact fun h => (Nat.mul_le_mul_left _ h).trans (Nat.le_add_left ..)

private def unitGrid (j : Fin (recovery i).free) : Grid i :=
  grid i fun a => if a.val = (recovery i).address j then 1 else 0

private theorem free_lane (j : Fin (recovery i).free) (l : Lanes i)
    (h : (recovery i).lanes ≤ l.val) : unitGrid j l = 0 := by
  funext a
  have pos : 0 < (recovery i).lanes := by
    by_contra! bad
    have := j.isLt
    simp [free,Nat.eq_zero_of_le_zero bad] at this
  have ne : (addressOf i (a,l)).val ≠ (recovery i).address j := by
    intro e
    have small := Nat.mod_lt j.val pos
    rw [address_val,address,Nat.mul_comm _ (recovery i).width,Nat.add_comm _ (j.val % _)] at e
    have m := congrArg (· % (recovery i).width) e
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l.isLt,
      Nat.mod_eq_of_lt (small.trans_le h |>.trans l.isLt)] at m
    omega
  simp [unitGrid,grid,ne]

/-- Pack the low changes in the coefficient order used by the rank proof. -/
private def pack (z : Fin (recovery i).free → Grid i) : (recovery i).Corrections :=
  fun j k => if h : k.val < (recovery i).prefixSize then
    let a := (addressOf i).symm ⟨k.val,h⟩
    z j a.2 a.1
  else 0

private theorem unpack (z : Fin (recovery i).free → Grid i) (low : ∀ j, Low (z j))
    (j : Fin (recovery i).free) :
    grid i (direction i (pack z) j) = unitGrid j + z j := by
  funext l t
  let a := addressOf i (t,l)
  have h := valid i
  obtain ⟨_,_,_,_,_,fit,inside,_⟩ := h
  have eq := binary (a.isLt.trans_le fit)
  change direction i (pack z) j a =
    (if a.val = (recovery i).address j then 1 else 0) + z j l t
  simp only [direction,directions,eq]
  by_cases small : a.val < (recovery i).cutoff
  · have ne := (small.trans_le (inside j).1).ne
    simp only [dite_eq_left small,ite_eq_right ne,zero_add,pack,dite_eq_left a.isLt,Fin.eta]
    simp [a]
  · rw [dite_eq_right small,low j l t (Or.inr ((large_iff l t).mp (not_lt.mp small))),add_zero]

/-- The correction coefficients exist before any field challenges are
drawn. All directions used by the rank proof leave direct readings fixed. -/
theorem corrections (order : Ordered c.code) (test : PositionTest c old) :
    ∃ d : (recovery i).Corrections, ∀ j,
      let x := grid i (direction i d j)
      openings c x = 0 ∧ old x = 0 ∧ ∀ l, (recovery i).lanes ≤ l.val → x l = 0 := by
  choose z hz using fun j => compensate c old order test (unitGrid j) (free_lane j)
  refine ⟨pack z, fun j => ?_⟩
  dsimp only
  rw [unpack z (fun k => (hz k).1)]
  refine ⟨(hz j).2.1,(hz j).2.2,fun l h => ?_⟩
  rw [Pi.add_apply,free_lane j l h,zero_add]
  exact funext fun t => (hz j).1 l t (Or.inl h)

open Ironwood.Outer.RS in
def profile (i : Fin 13) : {code : Ironwood.Outer.RS.Code (stage i) F // Ordered code} := by
  by_cases h : i.val < 4
  · rw [stage,ite_eq_left h]
    exact ⟨primary, additive_ordered _ _⟩
  by_cases g : i.val < 8
  · rw [stage,ite_eq_right h,ite_eq_left g]
    exact ⟨secondary, additive_ordered _ _⟩
  rw [stage,ite_eq_right h,ite_eq_right g]
  exact ⟨exitCode, additive_ordered _ _⟩

/-- The first fold of each new stage absorbs all previous queries. -/
def inherited (i : Fin 13) :=
  if i.val = 4 then S₁.queries else if i.val = 8 then S₂.queries else 0

structure Positions (i : Fin 13) where
  sample : Fin (stage i).queries ↪ (stage i).Position
  old : Grid i →ₗ[F] (Fin (inherited i) → F)
  pass : PositionTest ⟨(profile i).val,sample⟩ old

def Positions.sites (p : Positions i) : Sites (stage i) := ⟨(profile i).val,p.sample⟩

end Ironwood.Privacy.RS.Query.Fold
