import Review.PositionColumn
import Privacy.Sender
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! Candidate for the two Recovery links. The live encoder is unchanged.
Fix the fold challenges and both sets of distinct positions. A proposed
change to the old encoder adds z times selected odd coefficients to its
lowest coefficients. On differences at fixed exit the old readings become
A + z • B. A can be any fixed linear map, including one with duplicate
readings. B evaluates the selected coefficients at the old positions.
This bounds the proposed map only. The installed sender and verifier use the original basis. -/
noncomputable section
namespace Review.LinkShear
open Ironwood Privacy.RS Privacy.RS.Offline Privacy.RS.Concrete Query.Fold
open scoped Classical
set_option synthInstance.maxSize 5000
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

private theorem pencil {V : Type} [AddCommGroup V] [Module F V] {n : ℕ}
    (A B : V →ₗ[F] (Fin n → F)) (onto : Function.Surjective B) :
    ∃ bad : Finset F, bad.card ≤ n ∧ ∀ z ∉ bad, Function.Surjective (A + z • B) := by
  obtain ⟨R, right⟩ := B.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let T : Module.End F (Fin n → F) := -(A.comp R)
  refine ⟨T.charpoly.roots.toFinset, ?_, ?_⟩
  · refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
    simp [LinearMap.charpoly_natDegree]
  intro z hz y
  have inj : Function.Injective ((A + z • B).comp R) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x h
    rw [LinearMap.mem_ker] at h
    have eq : B (R x) = x := DFunLike.congr_fun right x
    have e : x ∈ T.eigenspace z := by
      rw [Module.End.mem_eigenspace_iff]
      change A (R x) + z • B (R x) = 0 at h
      rw [eq] at h
      exact neg_eq_of_add_eq_zero_right h
    by_contra hx
    have ev : T.HasEigenvalue z := Module.End.hasEigenvalue_iff.mpr (fun h => hx (h ▸ e))
    exact hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots T.charpoly_monic.ne_zero).mpr
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly T z).mp ev)))
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective inj y
  exact ⟨R x,hx⟩

variable {i : Fin 13} (c : Sites (stage i))

/-- The allowed corrections preserve every new opening and every reserved lane. -/
private def quiet : Submodule F (Grid i) where
  carrier := {x | Low x ∧ openings c x = 0}
  zero_mem' := by
    refine ⟨fun _ _ _ => rfl, ?_⟩
    funext l q
    have pad : padded (s := stage i) (0 : Fin (Height i) → F) = 0 := by funext j; simp [padded]
    simp [openings,pad]
  add_mem' := by
    rintro x y ⟨a,b⟩ ⟨g,h⟩
    exact ⟨fun l j e => by simp [a l j e,g l j e],by rw [openings_add,b,h,add_zero]⟩
  smul_mem' := by
    rintro a x ⟨lo,h⟩
    refine ⟨fun l j e => by simp [lo l j e],?_⟩
    funext l q
    have pad : padded (s := stage i) ((a • x) l) = a • padded (x l) := by
      funext j
      simp only [padded,Pi.smul_apply]
      split <;> simp
    change c.code.encode _ _ = _
    rw [pad,map_smul,Pi.smul_apply]
    change a • openings c x l q = 0
    simp [h]

variable {s : Outer.Schedule} (d : Sites s) (t : Fin s.queries ↪ Pivot i)

def tap (x : Grid i) (j : Fin s.queries) := x (t j).1.val (Review.Fields.Tests.level (t j))

/-- Evaluate the low coefficients contributed by the shear on the old domain. -/
def bonus : Grid i →ₗ[F] (Fin s.queries → F) where
  toFun x j := d.code.encode (padded (tap t x)) (d.sample j)
  map_add' x y := by
    funext j
    rw [show tap t (x+y) = tap t x + tap t y from rfl,padded_add,map_add]
    rfl
  map_smul' a x := by
    funext j
    have eq : padded (s := s) (tap t (a • x)) = a • padded (tap t x) := by
      funext k
      simp only [padded,Pi.smul_apply]
      split <;> simp [tap]
    rw [eq,map_smul]
    rfl

/-- Set each selected entry independently. Cancel the resulting new
openings using lower coefficients which are disjoint from all taps. -/
private theorem prescribe (order : Ordered c.code) (v : Fin s.queries → F) :
    ∃ x : quiet c, tap t x.val = v := by
  let addr := fun j => ((t j).1.val,Review.Fields.Tests.level (t j))
  have inj : Function.Injective addr := by
    intro a b h
    have e := Prod.mk.inj h
    exact t.injective (Prod.ext (Subtype.ext e.1)
      (Fin.ext (Nat.add_left_cancel (congrArg Fin.val e.2))))
  let p := Function.extend addr v 0
  let u : Grid i := fun l j => p (l,j)
  have lo : Low u := by
    intro l j outside
    have miss : ¬ ∃ a, addr a = (l,j) := by
      rintro ⟨a,ha⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
      have b := (t a).2.isLt
      unfold spare at b
      simp only [Review.Fields.Tests.level] at outside
      rcases outside with h|h
      · exact (t a).1.property.not_ge h
      · omega
    simp [u,p,Function.extend,miss]
  obtain ⟨pos,small,fit,_⟩ := dimensions i
  choose z hz using fun l => low_openings c order pos (Nat.le_add_right _ (extra i)) fit
    (-openings c u l)
  let w : Grid i := fun l => if l.val < (recovery i).lanes then z l else 0
  have quietLow : Low w := by
    intro l j h
    unfold w
    split
    · exact (hz l).2 j (small.trans (h.resolve_left (by omega)))
    rfl
  refine ⟨⟨u+w, fun l j e => by simp [lo l j e,quietLow l j e], ?_⟩,?_⟩
  · rw [openings_add]
    funext l q
    by_cases live : l.val < (recovery i).lanes
    · have eq : openings c w l q = -openings c u l q := by
        simpa only [openings,w,ite_eq_left live,Pi.neg_apply] using (hz l).1 q
      simp [eq]
    have zero : u l = 0 := funext fun j => lo l j (Or.inl (not_lt.mp live))
    have pad : padded (s := stage i) (0 : Fin (Height i) → F) = 0 := by funext j; simp [padded]
    simp [openings,w,live,zero,pad]
  · funext j
    have a : tap t u j = v j := inj.extend_apply v 0 j
    have b : tap t w j = 0 := by
      simp only [tap,w,ite_eq_left (t j).1.property]
      exact (hz _).2 _ (Nat.le_add_right ..)
    exact (congrArg₂ (· + ·) a b).trans (add_zero _)

theorem link (newOrder : Ordered c.code) (oldOrder : Ordered d.code)
    (pos : 0 < s.queries) (fit : s.queries ≤ 2^s.shape.m)
    (A : Grid i →ₗ[F] (Fin s.queries → F)) :
    ∃ bad : Finset F, bad.card ≤ s.queries ∧
      ∀ z ∉ bad, PositionTest c (A + z • bonus d t) := by
  have onto : Function.Surjective ((bonus d t).domRestrict (quiet c)) := by
    intro y
    obtain ⟨v,ev,_⟩ := low_openings d oldOrder pos (le_refl _) fit y
    obtain ⟨x,hx⟩ := prescribe c t newOrder v
    refine ⟨x,funext fun j => ?_⟩
    change d.code.encode (padded (tap t x.val)) (d.sample j) = y j
    rw [hx]
    exact ev j
  obtain ⟨bad,size,h⟩ := pencil (A.domRestrict (quiet c)) _ onto
  refine ⟨bad,size,fun z ok y => ?_⟩
  obtain ⟨x,hx⟩ := h z ok y
  exact ⟨x.val,x.property.1,x.property.2,hx⟩

/-- Enumerate the unreserved lanes of the first spare degree, then the next. -/
def taps (n : ℕ) (live : (recovery i).lanes ≤ (recovery i).width)
    (room : n ≤ spare i * (recovery i).lanes) : Fin n ↪ Pivot i where
  toFun j :=
    let a := finProdFinEquiv.symm (Fin.castLE room j)
    (⟨Fin.castLE live a.2,a.2.isLt⟩,a.1)
  inj' := by
    intro j k h
    obtain ⟨a,b⟩ := Prod.mk.inj h
    apply Fin.ext
    have e := finProdFinEquiv.symm.injective (Prod.ext b
      (Fin.ext (congrArg (fun l => l.val.val) a)))
    simpa using congrArg Fin.val e

def first := taps (i := 4) S₁.queries (by decide +kernel) (by decide +kernel)
def second := taps (i := 8) S₂.queries (by decide +kernel) (by decide +kernel)

open Ironwood.Outer in
theorem recovery_links (x : Query.Sample S₁) (y : Query.Sample S₂) (w : Query.Sample S₃)
    (A : Grid 4 →ₗ[F] (Fin S₁.queries → F)) (B : Grid 8 →ₗ[F] (Fin S₂.queries → F)) :
    ∃ bad : Finset F, bad.card ≤ 94 ∧ ∀ z ∉ bad,
      PositionTest (i := 4) ⟨RS.secondary,y⟩ (A + z • bonus ⟨RS.primary,x⟩ first) ∧
      PositionTest (i := 8) ⟨RS.exitCode,w⟩ (B + z • bonus ⟨RS.secondary,y⟩ second) := by
  obtain ⟨s,h,u⟩ := link (i := 4) (s := S₁) ⟨RS.secondary,y⟩ ⟨RS.primary,x⟩ first
    (profile 4).property (profile 0).property (by decide +kernel) (by decide +kernel) A
  obtain ⟨t,k,v⟩ := link (i := 8) (s := S₂) ⟨RS.exitCode,w⟩ ⟨RS.secondary,y⟩ second
    (profile 8).property (profile 4).property (by decide +kernel) (by decide +kernel) B
  refine ⟨s ∪ t,(Finset.card_union_le s t).trans (Nat.add_le_add h k),?_⟩
  intro z hz
  exact ⟨u z (fun e => hz (Finset.mem_union.mpr (.inl e))),
    v z (fun e => hz (Finset.mem_union.mpr (.inr e)))⟩


open Ironwood.Coding Review.Fields.Tests

/-- In the old column the new grid occupies the odd member of each pair. -/
def source (j : Fin s.queries) := 2 * (peak (t j)).val + 1

abbrev fitsSource (k : ℕ) :=
  ∀ j, k ≤ source t j ∧ source t j < 2^s.shape.m

theorem firstFits : fitsSource first S₁.queries := by decide +kernel
theorem secondFits : fitsSource second (Height 4) := by decide +kernel

def readTaps (fit : fitsSource t s.queries) (v : s.Column F) (j : Fin s.queries) :=
  v ((index _).symm ⟨source t j,(fit j).2⟩)

/-- Change the low coefficients before RS evaluation. -/
def shear (fit : fitsSource t s.queries) (z : F) (v : s.Column F) : s.Column F :=
  v + z • padded (readTaps t fit v)

theorem undo (fit : fitsSource t s.queries) (z : F) (v : s.Column F) :
    shear t fit (-z) (shear t fit z v) = v := by
  have same : readTaps t fit (shear t fit z v) = readTaps t fit v := by
    funext j
    simp [readTaps,shear,padded,not_lt.mpr (fit j).1]
  rw [shear,same,shear,neg_smul,add_neg_cancel_right]

theorem unchanged {k : ℕ} (fit : fitsSource t s.queries) (high : fitsSource t k)
    (z : F) (v : Fin k → F) :
    shear t fit z (padded v) = padded v := by
  have zero : readTaps t fit (padded v) = 0 := by
    funext j
    simp [readTaps,padded,not_lt.mpr (high j).1]
  have pad : padded (s := s) (0 : Fin s.queries → F) = 0 := by funext j; simp [padded]
  rw [shear,zero,pad,smul_zero,add_zero]

/-- In particular the second change leaves every grid used for the
first link untouched, even when both changes use the same scalar. -/
theorem middle (z : F) (v : Fin (Height 4) → F) :
    shear second (by decide +kernel) z (padded v) = padded v :=
  unchanged second _ secondFits z v

/-- At a fixed exit a difference has arbitrary odd coefficients x and
even coefficients determined by the fold. Only the odd values matter
for the contribution of the shear. -/
theorem contribution (fit : fitsSource t s.queries) (z : F)
    (v : s.Column F) (x : Grid i)
    (odd : ∀ b, ∀ k : Fin (recovery i).prefixSize, (index _ b).val = 2*k.val+1 →
      v b = x ((addressOf i).symm k).2 ((addressOf i).symm k).1) (j : Fin s.queries) :
    d.code.encode (shear t fit z v) (d.sample j) =
      d.code.encode v (d.sample j) + z * bonus d t x j := by
  have eq : readTaps t fit v = tap t x := by
    funext a
    unfold readTaps
    rw [odd _ (peak (t a)) (by simp [source])]
    simp [peak,tap]
  rw [shear,eq,map_add,map_smul]
  rfl

end Review.LinkShear
