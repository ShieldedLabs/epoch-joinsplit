import RankFree.LinkShear
import Ironwood.Online.Setup

/-! Recovery's proposed two new bases. The RS decoder and list bounds
work for every scalar, even if an adversary chooses it. Only the honest
privacy argument averages over the scalar. -/
noncomputable section
namespace Review.LinkShear
open Ironwood Privacy.RS Privacy.RS.Offline Privacy.RS.Concrete Query.Fold
open Ironwood.Coding Outer
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {s : Schedule} {i : Fin 13} (t : Fin s.queries ↪ Pivot i)
    (fit : fitsSource t s.queries) (z : F)

def changeBasis : s.Column F ≃ₗ[F] s.Column F where
  toFun := shear t fit z
  invFun := shear t fit (-z)
  left_inv := undo t fit z
  right_inv x := by simpa using undo t fit (-z) x
  map_add' a b := by
    unfold shear
    rw [show readTaps t fit (a+b) = readTaps t fit a + readTaps t fit b from rfl,
      padded_add,smul_add,add_add_add_comm]
  map_smul' a b := by
    funext j
    simp only [shear,Pi.add_apply,Pi.smul_apply,padded,readTaps,RingHom.id_apply]
    split <;> simp [mul_add,mul_left_comm]

def code (base : RS.Code s F) : RS.Code s F :=
  ⟨base.points,(changeBasis t fit z).trans base.basis⟩

theorem encode (base : RS.Code s F) (v : s.Column F) :
    (code t fit z base).encode v = base.encode (shear t fit z v) := rfl

theorem ordered (base : RS.Code s F) (h : Ordered base) : Ordered (code t fit z base) := by
  intro x d lo
  apply h (shear t fit z x)
  intro b large
  simp only [shear,Pi.add_apply,lo b large,zero_add,Pi.smul_apply,padded,readTaps]
  split
  · rename_i small
    rw [lo _ (by rw [Equiv.apply_symm_apply]; exact large.trans_le (small.le.trans (fit _).1)),
      smul_zero]
  exact smul_zero _

theorem secondLow : fitsSource second S₂.queries := by decide +kernel

def setup : Online.Setup :=
  ⟨code first firstFits z RS.primary,code second secondLow z RS.secondary⟩

theorem valid : Online.Valid (setup z) := Online.Setup.valid _

theorem orderedSetup : Ordered (setup z).first ∧ Ordered (setup z).second :=
  ⟨ordered _ _ _ _ (additive_ordered _ _),ordered _ _ _ _ (additive_ordered _ _)⟩

/-- At fixed exit the two children U,V satisfy (1-r)U+rV=0 on
differences. Use V as the independent variable. -/
def columnAt (i : Fin 13) (s : Schedule) (r : F) : Grid i →ₗ[F] s.Column F :=
  LinearMap.pi fun b =>
    let n := (index _ b).val
    if h : n/2 < (recovery i).prefixSize then
      let a := (addressOf i).symm ⟨n/2,h⟩
      let get := (LinearMap.proj a.1 : (Fin (Height i) → F) →ₗ[F] F).comp (LinearMap.proj a.2)
      if n % 2 = 1 then get else (-r / (1-r)) • get
    else 0

theorem odd (r : F) (x : Grid i) (b) (k : Fin (recovery i).prefixSize)
    (eq : (index s.shape.m b).val = 2*k.val+1) :
    columnAt i s r x b = x ((addressOf i).symm k).2 ((addressOf i).symm k).1 := by
  simp only [columnAt,LinearMap.pi_apply,eq,show (2*k.val+1)/2 = k.val by omega,
    show (2*k.val+1)%2 = 1 by omega,dite_eq_left k.isLt,ite_true]
  rfl

def inherited (i : Fin 13) (base : RS.Code s F) (xs : Query.Sample s) (r : F) :
    Grid i →ₗ[F] (Fin s.queries → F) :=
  LinearMap.pi fun j => (LinearMap.proj (xs j)).comp (base.encode.comp (columnAt i s r))

theorem readings (base : RS.Code s F) (xs : Query.Sample s) (r : F) :
    inherited i (code t fit z base) xs r =
      inherited i base xs r + z • bonus ⟨base,xs⟩ t := by
  apply LinearMap.ext
  intro x
  funext j
  exact contribution ⟨base,xs⟩ t fit z (columnAt i s r x) x (odd r x) j


/-- These are proof obligations on a fixed tape, never sender tests. -/
def good (xs : Query.Positions) (r u : F) : Prop :=
  PositionTest (i := 4) ⟨(setup z).second,xs.2.1⟩ (inherited 4 (setup z).first xs.1 r) ∧
  PositionTest (i := 8) ⟨RS.exitCode,xs.2.2⟩ (inherited 8 (setup z).second xs.2.1 u)

theorem exceptional (xs : Query.Positions) (r u : F) :
    ∃ bad : Finset F, bad.card ≤ 94 ∧ ∀ z ∉ bad, good z xs r u := by
  obtain ⟨bad,size,h⟩ := recovery_links xs.1 xs.2.1 xs.2.2
    (inherited 4 RS.primary xs.1 r) (inherited 8 RS.secondary xs.2.1 u)
  refine ⟨bad,size,fun a ha => ?_⟩
  obtain ⟨p,q⟩ := h a ha
  unfold good setup
  dsimp only
  rw [readings,readings]
  refine ⟨fun y => ?_,q⟩
  obtain ⟨x,lo,op,eq⟩ := p y
  refine ⟨x,lo,?_,eq⟩
  funext l j
  have eq := (encode second secondLow a RS.secondary (padded (x l))).trans
    (congrArg RS.secondary.encode (middle a (x l)))
  exact (congrFun eq (xs.2.1 j)).trans (congrFun (congrFun op l) j)

open Finset in
theorem failure (xs : Query.Positions) (r u : F) :
    (𝔼 z : F, if good z xs r u then (0 : ℝ) else 1) ≤ 94 / 2^128 := by
  obtain ⟨bad,size,h⟩ := exceptional xs r u
  refine le_trans (b := 𝔼 z : F, if z ∈ bad then (1:ℝ) else 0) ?_ ?_
  · apply expect_le_expect
    intro z _
    by_cases e : z ∈ bad
    · simp [e]; split <;> simp
    simp [e,h z e]
  rw [expect_eq_sum_div_card,card_univ, show Fintype.card F = 2^128 from Inner.card_gf128]
  simp only [Nat.cast_pow,Nat.cast_ofNat,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul,mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast size) (by positivity)

end Review.LinkShear
