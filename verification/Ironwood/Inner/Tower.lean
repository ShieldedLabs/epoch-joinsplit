module
public import examples.Frobenius
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Tower
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Two

/-! Binary polynomial certificates and the Monbijou tower, adapted from
Ironwood Protocols/Field. The dual basis directly implements DriftLab's interface. -/
@[expose] public section
noncomputable section
namespace Ironwood.Inner
open Finset DriftLab
open scoped Classical
set_option maxHeartbeats 4000000
/-- `r`-fold Frobenius endomorphism `x ↦ x ^ (2 ^ r)` in characteristic 2. -/
def frobIter {F : Type*} [CommRing F] [CharP F 2] : ℕ → (F →+* F)
  | 0 => RingHom.id F
  | r + 1 => (frobenius F 2).comp (frobIter r)

@[simp] theorem frobIter_zero {F : Type*} [CommRing F] [CharP F 2] (x : F) :
    frobIter 0 x = x := rfl

theorem frobIter_succ {F : Type*} [CommRing F] [CharP F 2] (r : ℕ) (x : F) :
    frobIter (r + 1) x = (frobIter r x) ^ 2 := rfl

theorem frobIter_apply {F : Type*} [CommRing F] [CharP F 2] :
    ∀ (r : ℕ) (x : F), frobIter r x = x ^ (2 ^ r)
  | 0, x => by simp
  | r + 1, x => by rw [frobIter_succ, frobIter_apply r x, ← pow_mul, pow_succ]

theorem frobIter_add_exp {F : Type*} [CommRing F] [CharP F 2] (a b : ℕ) (x : F) :
    frobIter a (frobIter b x) = frobIter (a + b) x := by
  rw [frobIter_apply, frobIter_apply, frobIter_apply, ← pow_mul, ← pow_add, add_comm]

theorem frobIter_period {F : Type*} [Field F] [Fintype F] [CharP F 2] {d : ℕ}
    (hcard : Fintype.card F = 2 ^ d) (x : F) :
    frobIter d x = x := by
  rw [frobIter_apply, ← hcard, FiniteField.pow_card]

theorem frobIter_mod {F : Type*} [Field F] [Fintype F] [CharP F 2] {d : ℕ}
    (hcard : Fintype.card F = 2 ^ d) (r : ℕ) (x : F) :
    frobIter r x = frobIter (r % d) x := by
  have hdiv : r = d * (r / d) + r % d := (Nat.div_add_mod r d).symm
  conv_lhs => rw [hdiv]
  rw [← frobIter_add_exp]
  have hmul : ∀ k (y : F), frobIter (d * k) y = y := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
        intro y
        rw [Nat.mul_succ, ← frobIter_add_exp, ih, frobIter_period hcard]
  exact hmul (r / d) _

/-- Cyclic inverse Frobenius `φ^(-r)` modulo period `d`: `frobInv d r = frobIter ((d - r % d) % d)`. -/
def frobInv {F : Type*} [CommRing F] [CharP F 2] (d r : ℕ) : F →+* F :=
  frobIter ((d - r % d) % d)

theorem frobIter_frobInv {F : Type*} [Field F] [Fintype F] [CharP F 2] {d : ℕ}
    (hd : 0 < d) (hcard : Fintype.card F = 2 ^ d) (r : ℕ) (x : F) :
    frobIter r (frobInv d r x) = x := by
  unfold frobInv
  rw [frobIter_add_exp, frobIter_mod hcard]
  have hmod : (r + (d - r % d) % d) % d = 0 := by
    have hlt : r % d < d := Nat.mod_lt r hd
    by_cases hr0 : r % d = 0
    · have hsub : (d - r % d) % d = 0 := by rw [hr0, Nat.sub_zero, Nat.mod_self]
      rw [hsub, add_zero]; exact hr0
    · have hlt2 : d - r % d < d := Nat.sub_lt hd (Nat.pos_of_ne_zero hr0)
      rw [Nat.mod_eq_of_lt hlt2, Nat.add_mod, Nat.mod_eq_of_lt hlt2,
        show r % d + (d - r % d) = d by omega, Nat.mod_self]
  rw [hmod]; rfl

/-- Field-valued absolute trace `trF d x = ∑_{r < d} x ^ (2 ^ r)` over `GF(2^d)`. -/
def trF {F : Type*} [CommRing F] [CharP F 2] (d : ℕ) (x : F) : F :=
  ∑ r : Fin d, frobIter r.val x

@[simp] theorem trF_zero {F : Type*} [CommRing F] [CharP F 2] (d : ℕ) :
    trF d (0 : F) = 0 := by
  simp [trF]

theorem trF_add {F : Type*} [CommRing F] [CharP F 2] (d : ℕ) (x y : F) :
    trF d (x + y) = trF d x + trF d y := by
  simp [trF, map_add, Finset.sum_add_distrib]

theorem trF_sq_eq_self {F : Type*} [Field F] [Fintype F] [CharP F 2] {d : ℕ}
    (hd : 0 < d) (hcard : Fintype.card F = 2 ^ d) (x : F) :
    (trF d x) ^ 2 = trF d x := by
  change frobenius F 2 (trF d x) = trF d x
  unfold trF
  rw [map_sum]
  let rot : Fin d ≃ Fin d :=
    { toFun := fun r => ⟨(r.val + 1) % d, Nat.mod_lt _ hd⟩
      invFun := fun r => ⟨(r.val + d - 1) % d, Nat.mod_lt _ hd⟩
      left_inv := fun ⟨r, hr⟩ => by
        apply Fin.ext; dsimp only
        by_cases h1 : r + 1 < d
        · rw [Nat.mod_eq_of_lt h1, show r + 1 + d - 1 = r + d by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        · have heq : r + 1 = d := by omega
          rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d)]
          omega
      right_inv := fun ⟨r, hr⟩ => by
        apply Fin.ext; dsimp only
        cases r with
        | zero =>
            rw [zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d),
              show d - 1 + 1 = d by omega, Nat.mod_self]
        | succ k =>
            rw [show k + 1 + d - 1 = k + d by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : k < d), Nat.mod_eq_of_lt hr] }
  have hstep : ∀ r : Fin d, frobenius F 2 (frobIter r.val x) = frobIter (rot r).val x := fun r => by
    change frobIter (r.val + 1) x = frobIter ((r.val + 1) % d) x
    exact frobIter_mod hcard (r.val + 1) x
  simp_rw [hstep]
  exact rot.sum_comp (fun r : Fin d => frobIter r.val x)

/-! Concrete `Monbijou` Binary Tower (`GF8 ↪ GF64 ↪ GF128`) -/

section ConcreteBinaryTower

open Polynomial

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Carryless multiplication of natural-number bitvectors (`GF(2)[X]` product). -/
def clmulAux (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (if b.testBit k then a <<< k else 0) ^^^ clmulAux a b k

def clmulNat (a b : ℕ) : ℕ :=
  clmulAux a b (Nat.log2 b + 1)

/-- Map a natural-number bitmask `a` to `∑_{k : bit_k(a) = 1} X^k ∈ (ZMod 2)[X]`. -/
def polyOfNatAux (a : ℕ) : ℕ → (ZMod 2)[X]
  | 0 => 0
  | k + 1 => (if a.testBit k then X ^ k else 0) + polyOfNatAux a k

def polyOfNat (a : ℕ) : (ZMod 2)[X] :=
  polyOfNatAux a (Nat.log2 a + 1)

private theorem coeff_polyOfNatAux (a : ℕ) :
    ∀ (n i : ℕ), (polyOfNatAux a n).coeff i = if i < n ∧ a.testBit i then 1 else 0
  | 0, i => by simp [polyOfNatAux]
  | n + 1, i => by
      simp only [polyOfNatAux, coeff_add, coeff_polyOfNatAux a n i]
      by_cases htest : a.testBit n
      · simp only [htest, ↓reduceIte, coeff_X_pow]
        by_cases hin : i = n
        · subst hin
          have hlt : i < i + 1 := Nat.lt_succ_self i
          simp [hlt, htest]
        · have hlt_iff : (i < n + 1) ↔ (i < n) := by omega
          simp [hin, hlt_iff]
      · simp only [htest, Bool.false_eq_true, ↓reduceIte, coeff_zero, zero_add]
        by_cases hin : i = n
        · subst hin; simp [htest]
        · have hlt_iff : (i < n + 1) ↔ (i < n) := by omega
          simp [hlt_iff]

theorem coeff_polyOfNat (a i : ℕ) :
    (polyOfNat a).coeff i = if a.testBit i then 1 else 0 := by
  unfold polyOfNat
  rw [coeff_polyOfNatAux]
  by_cases hi : i < Nat.log2 a + 1
  · simp [hi]
  · have hlt : a < 2 ^ i :=
      Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hfalse : a.testBit i = false := Nat.testBit_lt_two_pow hlt
    simp [hi, hfalse]

@[simp] theorem polyOfNat_zero : polyOfNat 0 = 0 := by
  ext i; simp [coeff_polyOfNat]

@[simp] theorem polyOfNat_one : polyOfNat 1 = 1 := by
  ext i
  rw [coeff_polyOfNat, coeff_one]
  cases i with
  | zero => rfl
  | succ k =>
      have hfalse : (1 : ℕ).testBit (k + 1) = false :=
        Nat.testBit_lt_two_pow (by have : 1 < 2 ^ (k + 1) := one_lt_pow₀ (by decide) (by omega); exact this)
      simp [hfalse]

@[simp] theorem polyOfNat_two : polyOfNat 2 = X := by
  ext i
  rw [coeff_polyOfNat, coeff_X]
  match i with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
      have hfalse : (2 : ℕ).testBit (k + 2) = false :=
        Nat.testBit_lt_two_pow (by
          have : 2 ^ 1 < 2 ^ (k + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
          simpa using this)
      simp [hfalse]

theorem polyOfNat_xor (a b : ℕ) :
    polyOfNat (a ^^^ b) = polyOfNat a + polyOfNat b := by
  ext i
  rw [coeff_polyOfNat, coeff_add, coeff_polyOfNat, coeff_polyOfNat, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem polyOfNat_shiftLeft (a s : ℕ) :
    polyOfNat (a <<< s) = polyOfNat a * X ^ s := by
  ext i
  rw [coeff_polyOfNat, coeff_mul_X_pow', coeff_polyOfNat, Nat.shiftLeft_eq,
    mul_comm a (2 ^ s), Nat.testBit_two_pow_mul]
  by_cases hs : s ≤ i
  · simp [hs]
  · simp [hs]

private theorem polyOfNat_clmulAux (a b : ℕ) :
    ∀ k : ℕ, polyOfNat (clmulAux a b k) = polyOfNat a * polyOfNatAux b k
  | 0 => by simp [clmulAux, polyOfNatAux]
  | k + 1 => by
      simp only [clmulAux, polyOfNatAux, polyOfNat_xor, polyOfNat_clmulAux a b k, mul_add]
      congr 1
      by_cases hb : b.testBit k
      · simp [hb, polyOfNat_shiftLeft]
      · simp [hb]

theorem polyOfNat_clmulNat (a b : ℕ) :
    polyOfNat (clmulNat a b) = polyOfNat a * polyOfNat b :=
  polyOfNat_clmulAux a b (Nat.log2 b + 1)

/-- Polynomial remainder loop over `ℕ` reducing bits `≥ d` modulo `p`. -/
def polyRemAux (p d : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | step + 1, a =>
      let next := if a.testBit (d + step) then a ^^^ (p <<< step) else a
      polyRemAux p d step next

def polyRem (p d a : ℕ) : ℕ :=
  polyRemAux p d (Nat.log2 a + 1 - d) a

def polySqMod (p d a : ℕ) : ℕ :=
  polyRem p d (clmulNat a a)

def iterSqMod (p d : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | n + 1, a => iterSqMod p d n (polySqMod p d a)

private theorem mk_polyOfNat_polyRemAux (p d : ℕ) :
    ∀ (k a : ℕ),
      AdjoinRoot.mk (polyOfNat p) (polyOfNat (polyRemAux p d k a)) =
        AdjoinRoot.mk (polyOfNat p) (polyOfNat a)
  | 0, _ => rfl
  | step + 1, a => by
      simp only [polyRemAux]
      rw [mk_polyOfNat_polyRemAux p d step]
      by_cases hb : a.testBit (d + step)
      · simp only [hb, ↓reduceIte, polyOfNat_xor, polyOfNat_shiftLeft, map_add, map_mul,
          AdjoinRoot.mk_self, zero_mul, add_zero]
      · simp [hb]

theorem mk_polyOfNat_polyRem (p d a : ℕ) :
    AdjoinRoot.mk (polyOfNat p) (polyOfNat (polyRem p d a)) =
      AdjoinRoot.mk (polyOfNat p) (polyOfNat a) :=
  mk_polyOfNat_polyRemAux p d (Nat.log2 a + 1 - d) a

theorem mk_polyOfNat_iterSqMod (p d : ℕ) :
    ∀ (n a : ℕ),
      AdjoinRoot.mk (polyOfNat p) (polyOfNat (iterSqMod p d n a)) =
        (AdjoinRoot.mk (polyOfNat p) (polyOfNat a)) ^ (2 ^ n)
  | 0, a => by simp [iterSqMod]
  | n + 1, a => by
      rw [iterSqMod, mk_polyOfNat_iterSqMod p d n, polySqMod, mk_polyOfNat_polyRem,
        polyOfNat_clmulNat, map_mul, ← sq, ← pow_mul, mul_comm 2 (2 ^ n), ← pow_succ]

private theorem mul_pred_add_pred_eq {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    A * B - 1 = A * (B - 1) + (A - 1) := by
  have hle : A ≤ A * B := Nat.le_mul_of_pos_right A (by omega)
  rw [Nat.mul_sub_one A B]
  omega

private theorem two_pow_dvd_two_pow_sub_one {d M : ℕ} (hdvd : d ∣ M) :
    (2 ^ d - 1) ∣ (2 ^ M - 1) := by
  rcases hdvd with ⟨q, rfl⟩
  induction q with
  | zero => simp
  | succ q ih =>
      have hstep : 2 ^ (d * (q + 1)) - 1 = 2 ^ d * (2 ^ (d * q) - 1) + (2 ^ d - 1) := by
        rw [mul_add, mul_one, pow_add, mul_comm (2 ^ (d * q)) (2 ^ d)]
        exact mul_pred_add_pred_eq Nat.one_le_two_pow Nat.one_le_two_pow
      rw [hstep]
      exact dvd_add (dvd_mul_of_dvd_right ih _) dvd_rfl

private theorem two_pow_sub_one_dvd_iff_dvd {d N : ℕ} (hd : 0 < d) :
    (2 ^ d - 1) ∣ (2 ^ N - 1) → d ∣ N := by
  intro hdvd
  have hmod_lt : N % d < d := Nat.mod_lt N hd
  have hdiv_eq : N = d * (N / d) + N % d := (Nat.div_add_mod N d).symm
  have hq_dvd : (2 ^ d - 1) ∣ (2 ^ (d * (N / d)) - 1) :=
    two_pow_dvd_two_pow_sub_one (dvd_mul_right d (N / d))
  have hsplit : 2 ^ N - 1 = 2 ^ (N % d) * (2 ^ (d * (N / d)) - 1) + (2 ^ (N % d) - 1) := by
    conv_lhs => rw [hdiv_eq, pow_add, mul_comm (2 ^ (d * (N / d))) (2 ^ (N % d))]
    exact mul_pred_add_pred_eq Nat.one_le_two_pow Nat.one_le_two_pow
  rw [hsplit] at hdvd
  have hrem_dvd : (2 ^ d - 1) ∣ (2 ^ (N % d) - 1) :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_right hq_dvd _)).mp hdvd
  have hrem_lt : 2 ^ (N % d) - 1 < 2 ^ d - 1 := by
    have hpow_lt : 2 ^ (N % d) < 2 ^ d := Nat.pow_lt_pow_right (by decide) hmod_lt
    have hge1 : 1 ≤ 2 ^ (N % d) := Nat.one_le_two_pow
    omega
  have hzero : 2 ^ (N % d) - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hrem_dvd hrem_lt
  have hmod0 : N % d = 0 := by
    by_contra hne
    have hgt : 1 < 2 ^ (N % d) := one_lt_pow₀ (by decide) hne
    omega
  exact Nat.dvd_of_mod_eq_zero hmod0

private theorem isUnit_of_natDegree_eq_zero_of_ne_zero {F : Type*} [Field F] {p : F[X]}
    (hdeg : p.natDegree = 0) (hne : p ≠ 0) : IsUnit p := by
  have hC : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hc_ne : p.coeff 0 ≠ 0 := fun hc => hne (by rw [hC, hc, map_zero])
  rw [hC]
  exact Polynomial.isUnit_C.mpr (IsUnit.mk0 (p.coeff 0) hc_ne)

/-- Rabin irreducibility criterion for degree-`2^k` polynomials over `GF(2)`:
if `X^(2^(2^k)) ≡ X (mod f)` and `gcd(X^(2^(2^(k-1))) + X, f) = 1`, then `f` is irreducible! -/
private theorem irreducible_of_rabin_pow2 {k p rHalf u v : ℕ}
    (hk : 1 ≤ k)
    (hf_monic : (polyOfNat p).Monic)
    (hf_deg : (polyOfNat p).natDegree = 2 ^ k)
    (hfull : iterSqMod p (2 ^ k) (2 ^ k) 2 = 2)
    (hhalf : iterSqMod p (2 ^ k) (2 ^ (k - 1)) 2 = rHalf)
    (hbezout : clmulNat (rHalf ^^^ 2) u ^^^ clmulNat p v = 1) :
    Irreducible (polyOfNat p) := by
  let f := polyOfNat p
  have hf_ne : f ≠ 0 := hf_monic.ne_zero
  have hdeg_ge2 : 2 ≤ f.natDegree := by
    rw [hf_deg]
    exact le_self_pow₀ (by decide) (by omega)
  have hf_not_unit : ¬ IsUnit f := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨g, hg_irr, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hf_not_unit hf_ne
  have : Fact (Irreducible g) := ⟨hg_irr⟩
  let K := AdjoinRoot g
  let pb := AdjoinRoot.powerBasis hg_irr.ne_zero
  let d := g.natDegree
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : g.natDegree = 0 := by omega
    exact hg_irr.1 (isUnit_of_natDegree_eq_zero_of_ne_zero hd0 hg_irr.ne_zero)
  let eK : K ≃ (Fin pb.dim → ZMod 2) := pb.basis.equivFun.toEquiv
  let : Fintype K := Fintype.ofEquiv (Fin pb.dim → ZMod 2) eK.symm
  have hcardK : Fintype.card K = 2 ^ d := by
    rw [Fintype.card_congr eK, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      AdjoinRoot.powerBasis_dim]
  have : CharP K 2 := charP_of_injective_algebraMap (RingHom.injective (algebraMap (ZMod 2) K)) 2
  -- Quotient map `(ZMod 2)[X] / (f) →+* K` since `g ∣ f`!
  have hroot_g_f : eval₂ (algebraMap (ZMod 2) K) (AdjoinRoot.root g) f = 0 := by
    rcases hg_dvd with ⟨h, hfh⟩
    rw [hfh, eval₂_mul, show eval₂ (algebraMap (ZMod 2) K) (AdjoinRoot.root g) g = 0 from
      AdjoinRoot.eval₂_root g, zero_mul]
  let liftF : AdjoinRoot f →+* K :=
    AdjoinRoot.lift (algebraMap (ZMod 2) K) (AdjoinRoot.root g) hroot_g_f
  have hlift_X : liftF (AdjoinRoot.mk f (polyOfNat 2)) = AdjoinRoot.root g := by
    rw [polyOfNat_two]; exact AdjoinRoot.lift_root _
  -- 1. `(root g)^(2^(2^k)) = root g` in `K`:
  have hα_full : (AdjoinRoot.root g) ^ (2 ^ (2 ^ k)) = AdjoinRoot.root g := by
    have h1 := congrArg liftF (mk_polyOfNat_iterSqMod p (2 ^ k) (2 ^ k) 2)
    rw [hfull, map_pow, hlift_X] at h1
    exact h1.symm
  -- Extend `x^(2^(2^k)) = x` to all `x ∈ K`:
  let φN : K →ₐ[ZMod 2] K :=
    { toRingHom := frobIter (2 ^ k)
      commutes' := fun c => by
        change frobIter (2 ^ k) (algebraMap (ZMod 2) K c) = algebraMap (ZMod 2) K c
        rw [frobIter_apply]
        fin_cases c
        · change (algebraMap (ZMod 2) K 0) ^ (2 ^ (2 ^ k)) = algebraMap (ZMod 2) K 0
          rw [map_zero, zero_pow (Nat.ne_of_gt (by positivity : 0 < 2 ^ (2 ^ k)))]
        · change (algebraMap (ZMod 2) K 1) ^ (2 ^ (2 ^ k)) = algebraMap (ZMod 2) K 1
          rw [map_one, one_pow] }
  have hφN_id : ∀ x : K, x ^ (2 ^ (2 ^ k)) = x := by
    intro x
    rw [← frobIter_apply (2 ^ k) x]
    change φN x = x
    have halg : φN = AlgHom.id (ZMod 2) K := by
      apply AdjoinRoot.algHom_ext
      change frobIter (2 ^ k) (AdjoinRoot.root g) = AdjoinRoot.root g
      rw [frobIter_apply, hα_full]
    exact AlgHom.congr_fun halg x
  -- Deduce `(2^d - 1) ∣ (2^(2^k) - 1)` from a cyclic generator of `Kˣ`:
  obtain ⟨γ, hγ_gen⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hγ_ord : orderOf γ = 2 ^ d - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hγ_gen, Nat.card_eq_fintype_card,
      Fintype.card_units, hcardK]
  have hγ_pow : γ ^ (2 ^ (2 ^ k) - 1) = 1 := by
    ext
    push_cast
    have hpos : 1 ≤ 2 ^ (2 ^ k) := Nat.one_le_two_pow
    have hmul : (γ : K) ^ (2 ^ (2 ^ k) - 1) * (γ : K) = (γ : K) := by
      rw [← pow_succ, Nat.sub_add_cancel hpos, hφN_id]
    exact mul_right_cancel₀ γ.ne_zero (hmul.trans (one_mul _).symm)
  have hd_dvd : d ∣ 2 ^ k :=
    two_pow_sub_one_dvd_iff_dvd hd_pos (hγ_ord ▸ orderOf_dvd_of_pow_eq_one hγ_pow)
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hd_dvd with ⟨j, hj_le, hd_eq⟩
  -- Rule out `j < k` via the Bezout certificate at `2^(k - 1)`:
  have hjk : j = k := by
    by_contra hne
    have hj_lt : j ≤ k - 1 := by omega
    have hd_dvd_half : d ∣ 2 ^ (k - 1) := by
      rw [hd_eq]; exact Nat.pow_dvd_pow 2 hj_lt
    have hord_dvd_half : (2 ^ d - 1) ∣ (2 ^ (2 ^ (k - 1)) - 1) :=
      two_pow_dvd_two_pow_sub_one hd_dvd_half
    have hα_half : (AdjoinRoot.root g) ^ (2 ^ (2 ^ (k - 1))) = AdjoinRoot.root g := by
      by_cases hα0 : AdjoinRoot.root g = 0
      · rw [hα0, zero_pow (by positivity)]
      · let uα : Kˣ := Units.mk0 (AdjoinRoot.root g) hα0
        have hu_card : uα ^ (2 ^ d - 1) = 1 := by
          have hc : Fintype.card Kˣ = 2 ^ d - 1 := by rw [Fintype.card_units, hcardK]
          rw [← hc]; exact pow_card_eq_one
        rcases hord_dvd_half with ⟨m, hm⟩
        have hu_half : uα ^ (2 ^ (2 ^ (k - 1)) - 1) = 1 := by
          rw [hm, pow_mul, hu_card, one_pow]
        have hval : (AdjoinRoot.root g) ^ (2 ^ (2 ^ (k - 1)) - 1) = 1 :=
          congrArg Units.val hu_half
        calc
          (AdjoinRoot.root g) ^ (2 ^ (2 ^ (k - 1)))
            = (AdjoinRoot.root g) ^ (2 ^ (2 ^ (k - 1)) - 1) * AdjoinRoot.root g := by
                rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
          _ = AdjoinRoot.root g := by rw [hval, one_mul]
    have hrHalf_zero : liftF (AdjoinRoot.mk f (polyOfNat rHalf)) = AdjoinRoot.root g := by
      have h1 := congrArg liftF (mk_polyOfNat_iterSqMod p (2 ^ k) (2 ^ (k - 1)) 2)
      rw [hhalf, map_pow, hlift_X, hα_half] at h1
      exact h1
    have hbez_poly :
        polyOfNat (rHalf ^^^ 2) * polyOfNat u + f * polyOfNat v = 1 := by
      have hb := congrArg polyOfNat hbezout
      simpa only [polyOfNat_xor, polyOfNat_clmulNat, polyOfNat_one] using hb
    have hbez_eval := congrArg (fun P => liftF (AdjoinRoot.mk f P)) hbez_poly
    simp only [map_add, map_mul, map_one, AdjoinRoot.mk_self, zero_mul, add_zero,
      polyOfNat_xor, hrHalf_zero, hlift_X, CharTwo.add_self_eq_zero] at hbez_eval
    exact zero_ne_one hbez_eval
  -- Since `j = k`, `g.natDegree = f.natDegree`, so `f = g * h` with `IsUnit h`, hence `Irreducible f`!
  subst hjk
  rcases hg_dvd with ⟨h, hfh⟩
  have hh_ne : h ≠ 0 := right_ne_zero_of_mul (hfh ▸ hf_ne)
  have hdeg_sum : f.natDegree = d + h.natDegree := by
    rw [hfh, Polynomial.natDegree_mul hg_irr.ne_zero hh_ne]
  have hh_deg0 : h.natDegree = 0 := by rw [hf_deg, hd_eq] at hdeg_sum; omega
  have hh_unit : IsUnit h := isUnit_of_natDegree_eq_zero_of_ne_zero hh_deg0 hh_ne
  refine ⟨hf_not_unit, fun a b hab => ?_⟩
  rcases hh_unit with ⟨uh, rfl⟩
  have hg_ab : g = (a * ↑uh⁻¹) * b := by
    calc
      g = (g * ↑uh) * ↑uh⁻¹ := by simp
      _ = f * ↑uh⁻¹ := by rw [← hfh]
      _ = (a * b) * ↑uh⁻¹ := by dsimp only [f]; rw [hab]
      _ = (a * ↑uh⁻¹) * b := by ring
  rcases hg_irr.isUnit_or_isUnit hg_ab with hau | hbu
  · exact Or.inl (by
      have hmul : IsUnit ((a * ↑uh⁻¹) * ↑uh) := hau.mul uh.isUnit
      simpa [mul_assoc] using hmul)
  · exact Or.inr hbu

/-- Raw natural-number bitmasks for `Monbijou` `P_8` (`0x11b`) and `P_64` (`(1 <<< 64) ||| 0x1b`). -/
def monbijouNat8 : ℕ := 0x11b
def monbijouNat64 : ℕ := (1 <<< 64) ||| 0x1b

/-- `Monbijou` degree-8 polynomial `x^8 + x^4 + x^3 + x + 1 ∈ (ZMod 2)[X]`. -/
def monbijouPoly8 : (ZMod 2)[X] :=
  X ^ 8 + X ^ 4 + X ^ 3 + X + 1

/-- `Monbijou` degree-64 polynomial `X^64 + X^4 + X^3 + X + 1 ∈ (ZMod 2)[X]`. -/
def monbijouPoly64 : (ZMod 2)[X] :=
  X ^ 64 + X ^ 4 + X ^ 3 + X + 1

theorem polyOfNat_monbijou8 : polyOfNat monbijouNat8 = monbijouPoly8 := by
  ext i
  rw [coeff_polyOfNat]
  unfold monbijouPoly8
  simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one]
  by_cases hi : i ≤ 8
  · interval_cases i <;> decide
  · have hlt : monbijouNat8 < 2 ^ i := by
      have : monbijouNat8 < 2 ^ 9 := by decide
      exact this.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have htb : monbijouNat8.testBit i = false := Nat.testBit_lt_two_pow hlt
    have h8 : i ≠ 8 := by omega
    have h4 : i ≠ 4 := by omega
    have h3 : i ≠ 3 := by omega
    have h1 : 1 ≠ i := by omega
    have h0 : i ≠ 0 := by omega
    simp [htb, h8, h4, h3, h1, h0]

theorem polyOfNat_monbijou64 : polyOfNat monbijouNat64 = monbijouPoly64 := by
  ext i
  rw [coeff_polyOfNat]
  unfold monbijouPoly64
  simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one]
  by_cases hi : i = 64
  · subst hi; decide
  · by_cases hlo : i ≤ 4
    · interval_cases i <;> decide
    · have htb : monbijouNat64.testBit i = false := by
        unfold monbijouNat64
        rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        have hlt1b : (0x1b : ℕ) < 2 ^ i :=
          (show (0x1b : ℕ) < 2 ^ 5 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow hlt1b]
        simp [Ne.symm hi]
      have h4 : i ≠ 4 := by omega
      have h3 : i ≠ 3 := by omega
      have h1 : 1 ≠ i := by omega
      have h0 : i ≠ 0 := by omega
      simp [htb, hi, h4, h3, h1, h0]

theorem monbijouPoly8_monic_and_deg :
    monbijouPoly8.Monic ∧ monbijouPoly8.natDegree = 8 := by
  unfold monbijouPoly8
  have hd : (X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree < (X ^ 8 : (ZMod 2)[X]).natDegree := by
    compute_degree!
  have hrew : (X ^ 8 + X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X]) = X ^ 8 + (X ^ 4 + X ^ 3 + X + 1) := by ring
  rw [hrew]
  exact ⟨(monic_X_pow 8).add_of_left (Polynomial.degree_lt_degree hd),
    (Polynomial.natDegree_add_eq_left_of_natDegree_lt hd).trans (Polynomial.natDegree_X_pow 8)⟩

theorem monbijouPoly64_monic_and_deg :
    monbijouPoly64.Monic ∧ monbijouPoly64.natDegree = 64 := by
  unfold monbijouPoly64
  have hd : (X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree < (X ^ 64 : (ZMod 2)[X]).natDegree := by
    compute_degree!
  have hrew : (X ^ 64 + X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X]) = X ^ 64 + (X ^ 4 + X ^ 3 + X + 1) := by ring
  rw [hrew]
  exact ⟨(monic_X_pow 64).add_of_left (Polynomial.degree_lt_degree hd),
    (Polynomial.natDegree_add_eq_left_of_natDegree_lt hd).trans (Polynomial.natDegree_X_pow 64)⟩

theorem irreducible_monbijouPoly8 : Irreducible monbijouPoly8 := by
  rw [← polyOfNat_monbijou8]
  exact irreducible_of_rabin_pow2 (k := 3) (rHalf := 0x5e) (u := 0x51) (v := 0x13)
    (by decide)
    (polyOfNat_monbijou8.symm ▸ monbijouPoly8_monic_and_deg.1)
    (polyOfNat_monbijou8.symm ▸ monbijouPoly8_monic_and_deg.2)
    (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
theorem irreducible_monbijouPoly64 : Irreducible monbijouPoly64 := by
  rw [← polyOfNat_monbijou64]
  exact irreducible_of_rabin_pow2 (k := 6)
    (rHalf := 0x5c62236777028505) (u := 0x53cad161bf5a89c7) (v := 0x12014269067698ac)
    (by decide)
    (polyOfNat_monbijou64.symm ▸ monbijouPoly64_monic_and_deg.1)
    (polyOfNat_monbijou64.symm ▸ monbijouPoly64_monic_and_deg.2)
    (by decide) (by decide) (by decide)

instance instFactIrreducibleMonbijou8 : Fact (Irreducible monbijouPoly8) :=
  ⟨irreducible_monbijouPoly8⟩

instance instFactIrreducibleMonbijou64 : Fact (Irreducible monbijouPoly64) :=
  ⟨irreducible_monbijouPoly64⟩

/-- Concrete 8-bit `Monbijou` lane field `GF(2^8) = F_2[x] / (x^8 + x^4 + x^3 + x + 1)`. -/
abbrev GF8 := AdjoinRoot monbijouPoly8

/-- Concrete 64-bit `Monbijou` base field `GF(2^64) = F_2[X] / (X^64 + X^4 + X^3 + X + 1)`. -/
abbrev GF64 := AdjoinRoot monbijouPoly64

/-- Canonical generator `x` of `Monbijou` `GF8`. -/
def monbijouX8 : GF8 := AdjoinRoot.root monbijouPoly8

/-- Canonical generator `X` of `Monbijou` `GF64`. -/
def monbijouX64 : GF64 := AdjoinRoot.root monbijouPoly64

instance instCharPGF8 : CharP GF8 2 :=
  charP_of_injective_algebraMap (RingHom.injective (algebraMap (ZMod 2) GF8)) 2

instance instCharPGF64 : CharP GF64 2 :=
  charP_of_injective_algebraMap (RingHom.injective (algebraMap (ZMod 2) GF64)) 2

/-- Power basis `{1, x, …, x^7}` of `GF8` over `ZMod 2`. -/
def gf8PowerBasis : PowerBasis (ZMod 2) GF8 :=
  AdjoinRoot.powerBasis irreducible_monbijouPoly8.ne_zero

/-- Power basis `{1, X, …, X^63}` of `GF64` over `ZMod 2`. -/
def gf64PowerBasis : PowerBasis (ZMod 2) GF64 :=
  AdjoinRoot.powerBasis irreducible_monbijouPoly64.ne_zero

noncomputable instance instFintypeGF8 : Fintype GF8 :=
  Fintype.ofEquiv (Fin gf8PowerBasis.dim → ZMod 2) gf8PowerBasis.basis.equivFun.toEquiv.symm

noncomputable instance instFintypeGF64 : Fintype GF64 :=
  Fintype.ofEquiv (Fin gf64PowerBasis.dim → ZMod 2) gf64PowerBasis.basis.equivFun.toEquiv.symm

theorem card_gf8 : Fintype.card GF8 = 2 ^ 8 := by
  rw [Fintype.card_congr gf8PowerBasis.basis.equivFun.toEquiv, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, gf8PowerBasis, AdjoinRoot.powerBasis_dim, monbijouPoly8_monic_and_deg.2]

theorem card_gf64 : Fintype.card GF64 = 2 ^ 64 := by
  rw [Fintype.card_congr gf64PowerBasis.basis.equivFun.toEquiv, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, gf64PowerBasis, AdjoinRoot.powerBasis_dim, monbijouPoly64_monic_and_deg.2]

/-- Quadratic tower step `Y^2 + X · Y + 1 ∈ GF64[Y]` (`src/field/gf128.rs`). -/
def monbijouQuadPoly : GF64[X] :=
  X ^ 2 + C monbijouX64 * X + 1

theorem monbijouQuadPoly_monic_and_deg :
    monbijouQuadPoly.Monic ∧ monbijouQuadPoly.natDegree = 2 := by
  unfold monbijouQuadPoly
  have hd : (C monbijouX64 * X + 1 : GF64[X]).natDegree < (X ^ 2 : GF64[X]).natDegree := by
    compute_degree!
  have hrew : (X ^ 2 + C monbijouX64 * X + 1 : GF64[X]) = X ^ 2 + (C monbijouX64 * X + 1) := by ring
  rw [hrew]
  exact ⟨(monic_X_pow 2).add_of_left (Polynomial.degree_lt_degree hd),
    (Polynomial.natDegree_add_eq_left_of_natDegree_lt hd).trans (Polynomial.natDegree_X_pow 2)⟩

private def trIterNat64 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, a => a ^^^ trIterNat64 n (polySqMod monbijouNat64 64 a)

private theorem mk_trIterNat64 :
    ∀ (n a : ℕ),
      AdjoinRoot.mk (polyOfNat monbijouNat64) (polyOfNat (trIterNat64 n a)) =
        ∑ r ∈ Finset.range n,
          (AdjoinRoot.mk (polyOfNat monbijouNat64) (polyOfNat a)) ^ (2 ^ r)
  | 0, _ => by simp [trIterNat64]
  | n + 1, a => by
      rw [Finset.sum_range_succ', trIterNat64, polyOfNat_xor, map_add, pow_zero, pow_one,
        mk_trIterNat64 n (polySqMod monbijouNat64 64 a)]
      have hsq : AdjoinRoot.mk (polyOfNat monbijouNat64) (polyOfNat (polySqMod monbijouNat64 64 a)) =
          (AdjoinRoot.mk (polyOfNat monbijouNat64) (polyOfNat a)) ^ 2 := by
        rw [polySqMod, mk_polyOfNat_polyRem, polyOfNat_clmulNat, map_mul, ← sq]
      rw [hsq, add_comm]
      refine congrArg (· + AdjoinRoot.mk (polyOfNat monbijouNat64) (polyOfNat a)) ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← pow_mul, mul_comm 2 (2 ^ k), ← pow_succ]

set_option maxRecDepth 32768 in
theorem irreducible_monbijouQuadPoly : Irreducible monbijouQuadPoly := by
  have ⟨hmonic, hdeg2⟩ := monbijouQuadPoly_monic_and_deg
  have hno_root : ∀ y : GF64, monbijouQuadPoly.eval y ≠ 0 := by
    intro y hy
    unfold monbijouQuadPoly at hy
    simp only [eval_add, eval_pow, eval_mul, eval_C, eval_X, eval_one] at hy
    let xInvNat : ℕ := (1 <<< 63) ||| 0x0d
    let xInv : GF64 := AdjoinRoot.mk monbijouPoly64 (polyOfNat xInvNat)
    have hx_mul_inv : monbijouX64 * xInv = 1 := by
      have hnat : polyRem monbijouNat64 64 (clmulNat 2 xInvNat) = 1 := by decide
      have hm := mk_polyOfNat_polyRem monbijouNat64 64 (clmulNat 2 xInvNat)
      rw [hnat, polyOfNat_one, polyOfNat_clmulNat, polyOfNat_two, polyOfNat_monbijou64, map_mul] at hm
      exact hm.symm
    let w : GF64 := y * xInv + xInv
    have hw_eq : w ^ 2 + w = xInv := by
      have hmul := congrArg (fun t => t * xInv ^ 2) hy
      rw [zero_mul] at hmul
      have h1 : (y ^ 2 + monbijouX64 * y + 1) * xInv ^ 2 = (y * xInv) ^ 2 + (y * xInv) + xInv ^ 2 := by
        calc
          (y ^ 2 + monbijouX64 * y + 1) * xInv ^ 2
            = (y * xInv) ^ 2 + (monbijouX64 * xInv) * (y * xInv) + xInv ^ 2 := by ring
          _ = (y * xInv) ^ 2 + (y * xInv) + xInv ^ 2 := by rw [hx_mul_inv, one_mul]
      rw [h1] at hmul
      have hw_sq : w ^ 2 = (y * xInv) ^ 2 + xInv ^ 2 := by
        change frobenius GF64 2 (y * xInv + xInv) = frobenius GF64 2 (y * xInv) + frobenius GF64 2 xInv
        exact map_add _ _ _
      calc
        w ^ 2 + w = ((y * xInv) ^ 2 + (y * xInv) + xInv ^ 2) + xInv := by
          rw [hw_sq]; dsimp only [w]; ring
        _ = 0 + xInv := by rw [hmul]
        _ = xInv := zero_add xInv
    have htr_lhs : trF 64 (w ^ 2 + w) = 0 := by
      rw [trF_add]
      have hsq : trF 64 (w ^ 2) = (trF 64 w) ^ 2 := by
        change trF 64 (frobenius GF64 2 w) = frobenius GF64 2 (trF 64 w)
        unfold trF; rw [map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        change frobIter r.val (frobIter 1 w) = frobIter 1 (frobIter r.val w)
        rw [frobIter_add_exp, frobIter_add_exp, add_comm]
      rw [hsq, trF_sq_eq_self (by decide) card_gf64 w, CharTwo.add_self_eq_zero]
    have htr_rhs : trF 64 xInv = 1 := by
      have hnat : trIterNat64 64 xInvNat = 1 := by decide
      have hm := mk_trIterNat64 64 xInvNat
      rw [hnat, polyOfNat_one, polyOfNat_monbijou64, map_one] at hm
      rw [← hm.symm]
      unfold trF
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun r _ => frobIter_apply r.val xInv
    rw [hw_eq, htr_rhs] at htr_lhs
    exact one_ne_zero htr_lhs
  -- Conclude `Irreducible monbijouQuadPoly` from degree 2 + no roots!
  refine ⟨?_, fun a b hab => ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have ha_ne : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hmonic.ne_zero)
    have hb_ne : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hmonic.ne_zero)
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, hdeg2]
    by_cases ha0 : a.natDegree = 0
    · exact Or.inl (isUnit_of_natDegree_eq_zero_of_ne_zero ha0 ha_ne)
    · by_cases hb0 : b.natDegree = 0
      · exact Or.inr (isUnit_of_natDegree_eq_zero_of_ne_zero hb0 hb_ne)
      · have ha1 : a.natDegree = 1 := by omega
        have hc_ne : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha_ne
        let r : GF64 := -a.coeff 0 / a.leadingCoeff
        have ha_form : a = C (a.coeff 1) * X + C (a.coeff 0) :=
          Polynomial.eq_X_add_C_of_natDegree_le_one ha1.le
        have hc1 : a.coeff 1 = a.leadingCoeff := by
          rw [← ha1]; rfl
        have har : a.eval r = 0 := by
          rw [ha_form, hc1, eval_add, eval_mul, eval_C, eval_X, eval_C]
          dsimp only [r]
          field_simp [hc_ne]
          ring
        have hqr : monbijouQuadPoly.eval r = 0 := by
          rw [hab, eval_mul, har, zero_mul]
        exact absurd hqr (hno_root r)

instance instFactIrreducibleMonbijouQuad : Fact (Irreducible monbijouQuadPoly) :=
  ⟨irreducible_monbijouQuadPoly⟩

/-- Concrete 128-bit `Monbijou` extension field `GF(2^128) = GF64[Y] / (Y^2 + X · Y + 1)`. -/
abbrev GF128 := AdjoinRoot monbijouQuadPoly

/-- Canonical quadratic generator `Y` of `Monbijou` `GF128` over `GF64`. -/
def monbijouY128 : GF128 := AdjoinRoot.root monbijouQuadPoly

instance instCharPGF128 : CharP GF128 2 :=
  charP_of_injective_algebraMap (RingHom.injective (algebraMap GF64 GF128)) 2

/-- Power basis `{1, Y}` of `GF128` over `GF64`. -/
def gf128QuadPowerBasis : PowerBasis GF64 GF128 :=
  AdjoinRoot.powerBasis irreducible_monbijouQuadPoly.ne_zero

/-- Canonical computable `ZMod 2`-algebra embedding `GF64 →ₐ[ZMod 2] GF128` (`w_0 ↦ w_0 + 0 · Y`). -/
def gf64Hom : GF64 →ₐ[ZMod 2] GF128 :=
  IsScalarTower.toAlgHom (ZMod 2) GF64 GF128

/-- Explicit `ZMod 2`-linear isomorphism `GF128 ≃ₗ[ZMod 2] (Fin 128 → ZMod 2)` via `(1, Y)` over `GF64`
and `(1, X, …, X^63)` over `ZMod 2`. -/
def monbijouCoordEquiv : GF128 ≃ₗ[ZMod 2] (Fin 128 → ZMod 2) :=
  let hdim64 : gf64PowerBasis.dim = 64 := by
    rw [gf64PowerBasis, AdjoinRoot.powerBasis_dim, monbijouPoly64_monic_and_deg.2]
  let hdim2 : gf128QuadPowerBasis.dim = 2 := by
    rw [gf128QuadPowerBasis, AdjoinRoot.powerBasis_dim, monbijouQuadPoly_monic_and_deg.2]
  let e2 : GF128 ≃ₗ[ZMod 2] (Fin 2 → GF64) :=
    (gf128QuadPowerBasis.basis.equivFun.restrictScalars (ZMod 2)).trans
      (LinearEquiv.piCongrLeft (ZMod 2) (fun _ => GF64) (finCongr hdim2))
  let e64 : GF64 ≃ₗ[ZMod 2] (Fin 64 → ZMod 2) :=
    gf64PowerBasis.basis.equivFun.trans
      (LinearEquiv.piCongrLeft (ZMod 2) (fun _ => ZMod 2) (finCongr hdim64))
  let eNested : (Fin 2 → GF64) ≃ₗ[ZMod 2] (Fin 2 → Fin 64 → ZMod 2) :=
    LinearEquiv.piCongrRight (fun _ => e64)
  let eFlat : (Fin 2 → Fin 64 → ZMod 2) ≃ₗ[ZMod 2] (Fin 128 → ZMod 2) :=
    { toFun := fun f k => f ⟨k.val / 64, by have := k.isLt; omega⟩ ⟨k.val % 64, Nat.mod_lt _ (by decide)⟩
      invFun := fun g t i => g ⟨i.val + 64 * t.val, by have := i.isLt; have := t.isLt; omega⟩
      left_inv := fun f => by
        funext t i
        have hi := i.isLt
        have ht := t.isLt
        have hdiv : (i.val + 64 * t.val) / 64 = t.val := by omega
        have hmod : (i.val + 64 * t.val) % 64 = i.val := by omega
        exact congrArg₂ f (Fin.ext hdiv) (Fin.ext hmod)
      right_inv := fun g => by
        funext k
        exact congrArg g (Fin.ext (by dsimp; omega))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e2.trans (eNested.trans eFlat)

/-- Explicit `Monbijou` `ZMod 2`-basis `{1, X, …, X^63, Y, Y X, …, Y X^63}` of `GF128`,
matching `F128::basis(j)` in `src/field/gf128.rs` -/
def monbijouBasis : Module.Basis (Fin 128) (ZMod 2) GF128 :=
  Module.Basis.ofEquivFun monbijouCoordEquiv

noncomputable instance instFintypeGF128 : Fintype GF128 :=
  Fintype.ofEquiv (Fin 128 → ZMod 2) monbijouCoordEquiv.toEquiv.symm

theorem card_gf128 : Fintype.card GF128 = 2 ^ 128 := by
  rw [Fintype.card_congr monbijouCoordEquiv.toEquiv, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]

theorem finrank_gf128 : Module.finrank (ZMod 2) GF128 = 128 := by
  rw [Module.finrank_eq_card_basis monbijouBasis, Fintype.card_fin]

/-- Canonical root `alpha_8 = 0x033ce8beddc8a656` of `x^8 + x^4 + x^3 + x + 1 = 0` inside `Monbijou` `GF64`
(matching `canonical_gf8_root_in_gf64()` in `src/field/gf8.rs`). -/
def monbijouAlpha8Nat : ℕ := 0x033ce8beddc8a656

def monbijouAlpha8 : GF64 :=
  AdjoinRoot.mk monbijouPoly64 (polyOfNat monbijouAlpha8Nat)

set_option maxRecDepth 32768 in
theorem monbijouPoly8_aeval_alpha8 :
    Polynomial.aeval monbijouAlpha8 monbijouPoly8 = 0 := by
  let a := monbijouAlpha8Nat
  let a2 := polyRem monbijouNat64 64 (clmulNat a a)
  let a3 := polyRem monbijouNat64 64 (clmulNat a2 a)
  let a4 := polyRem monbijouNat64 64 (clmulNat a2 a2)
  let a8 := polyRem monbijouNat64 64 (clmulNat a4 a4)
  have hzero : a8 ^^^ a4 ^^^ a3 ^^^ a ^^^ 1 = 0 := by decide
  have mk_eq : ∀ u v : ℕ,
      AdjoinRoot.mk monbijouPoly64 (polyOfNat (polyRem monbijouNat64 64 (clmulNat u v))) =
        AdjoinRoot.mk monbijouPoly64 (polyOfNat u) * AdjoinRoot.mk monbijouPoly64 (polyOfNat v) := by
    intro u v
    have hm := mk_polyOfNat_polyRem monbijouNat64 64 (clmulNat u v)
    rw [polyOfNat_monbijou64, polyOfNat_clmulNat, map_mul] at hm
    exact hm
  have ha1 : AdjoinRoot.mk monbijouPoly64 (polyOfNat a) = monbijouAlpha8 := rfl
  have ha2 : AdjoinRoot.mk monbijouPoly64 (polyOfNat a2) = monbijouAlpha8 ^ 2 := by
    dsimp [a2]; rw [mk_eq, ha1, sq]
  have ha3 : AdjoinRoot.mk monbijouPoly64 (polyOfNat a3) = monbijouAlpha8 ^ 3 := by
    dsimp [a3]; rw [mk_eq, ha2, ha1]; ring
  have ha4 : AdjoinRoot.mk monbijouPoly64 (polyOfNat a4) = monbijouAlpha8 ^ 4 := by
    dsimp [a4]; rw [mk_eq, ha2]; ring
  have ha8 : AdjoinRoot.mk monbijouPoly64 (polyOfNat a8) = monbijouAlpha8 ^ 8 := by
    dsimp [a8]; rw [mk_eq, ha4]; ring
  have hsum : monbijouAlpha8 ^ 8 + monbijouAlpha8 ^ 4 + monbijouAlpha8 ^ 3 + monbijouAlpha8 + 1 = 0 := by
    have hm := congrArg (fun n => AdjoinRoot.mk monbijouPoly64 (polyOfNat n)) hzero
    simp only [polyOfNat_xor, polyOfNat_one, polyOfNat_zero, map_add, map_one, map_zero,
      ha8, ha4, ha3, ha1] at hm
    exact hm
  unfold monbijouPoly8
  simpa [map_add, map_pow, aeval_X] using hsum

/-- Canonical computable `ZMod 2`-algebra embedding `GF8 →ₐ[ZMod 2] GF64` (`x ↦ alpha_8`). -/
def gf8ToGf64 : GF8 →ₐ[ZMod 2] GF64 :=
  AdjoinRoot.liftAlgHom monbijouPoly8 (Algebra.ofId (ZMod 2) GF64) monbijouAlpha8
    monbijouPoly8_aeval_alpha8

@[simp] theorem gf8ToGf64_X8 : gf8ToGf64 monbijouX8 = monbijouAlpha8 :=
  AdjoinRoot.lift_root monbijouPoly8_aeval_alpha8

/-- Canonical computable `ZMod 2`-algebra embedding `GF8 →ₐ[ZMod 2] GF128` (`phi_8` in `gf8.rs`). -/
def gf8Hom : GF8 →ₐ[ZMod 2] GF128 :=
  gf64Hom.comp gf8ToGf64

/-- Map a `64`-bit unsigned word `u : UInt64` directly to its `Monbijou` `GF64` element
using the low bit as the constant coefficient. -/
def gf64FromU64 (u : UInt64) : GF64 :=
  AdjoinRoot.mk monbijouPoly64 (polyOfNat u.toNat)

@[simp] theorem gf64FromU64_zero : gf64FromU64 0 = 0 := by
  simp [gf64FromU64]

@[simp] theorem gf64FromU64_one : gf64FromU64 1 = 1 := by
  simp [gf64FromU64]

theorem gf64FromU64_xor (a b : UInt64) :
    gf64FromU64 (a ^^^ b) = gf64FromU64 a + gf64FromU64 b := by
  unfold gf64FromU64
  rw [UInt64.toNat_xor, polyOfNat_xor, map_add]

theorem gf64FromU64_shiftLeft_one (j : Fin 64) :
    gf64FromU64 ((1 : UInt64) <<< UInt64.ofNat j.val) = monbijouX64 ^ j.val := by
  unfold gf64FromU64 monbijouX64
  have hj_lt : j.val < UInt64.size := j.isLt.trans (by decide)
  have hsh_lt : 1 <<< j.val < UInt64.size := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) j.isLt
  have hsh : ((1 : UInt64) <<< UInt64.ofNat j.val).toNat = 1 <<< j.val := by
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_one]
    change 1 <<< ((j.val % 2 ^ 64) % 64) % 2 ^ 64 = 1 <<< j.val
    have h1 : j.val % 2 ^ 64 = j.val := Nat.mod_eq_of_lt hj_lt
    have h2 : 1 <<< j.val % 2 ^ 64 = 1 <<< j.val := Nat.mod_eq_of_lt hsh_lt
    rw [h1, Nat.mod_eq_of_lt j.isLt, h2]
  rw [hsh, polyOfNat_shiftLeft, polyOfNat_one, one_mul, map_pow, AdjoinRoot.mk_X]

theorem gf64FromU64_injective : Function.Injective gf64FromU64 := by
  intro a b heq
  have hdiff : AdjoinRoot.mk monbijouPoly64 (polyOfNat (a ^^^ b).toNat) = 0 := by
    have hx := gf64FromU64_xor a b
    rw [heq, CharTwo.add_self_eq_zero] at hx
    exact hx
  let p := polyOfNat (a ^^^ b).toNat
  by_contra hne
  have hx_ne : (a ^^^ b).toNat ≠ 0 := by
    intro h0
    apply hne
    have hab : a ^^^ b = 0 := UInt64.toNat_inj.mp h0
    have h1 : (a ^^^ b) ^^^ b = 0 ^^^ b := congrArg (· ^^^ b) hab
    simpa [UInt64.xor_assoc] using h1
  have hp_ne : p ≠ 0 := by
    intro hp0
    obtain ⟨i, hi⟩ : ∃ i, (a ^^^ b).toNat.testBit i = true := Nat.exists_testBit_of_ne_zero hx_ne
    have hc := congrArg (fun q => q.coeff i) hp0
    rw [coeff_polyOfNat, hi] at hc
    exact one_ne_zero hc
  have hp_deg_le : p.natDegree ≤ 63 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [coeff_polyOfNat]
    have h2m : 2 ^ 64 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    have hlt : (a ^^^ b).toNat < 2 ^ m := (UInt64.toNat_lt_size (a ^^^ b)).trans_le h2m
    rw [Nat.testBit_lt_two_pow hlt]; rfl
  have hdvd : monbijouPoly64 ∣ p := AdjoinRoot.mk_eq_zero.mp hdiff
  have hdeg_ge : monbijouPoly64.natDegree ≤ p.natDegree := Polynomial.natDegree_le_of_dvd hdvd hp_ne
  rw [monbijouPoly64_monic_and_deg.2] at hdeg_ge
  omega

/-- DriftLab trace pairing for the word basis `{X^k, Y X^k}`. -/
def gf128TraceBasis : Frobenius.Basis GF128 := by
  let Bform := Algebra.traceForm (ZMod 2) GF128
  have hnondeg : Bform.Nondegenerate := traceForm_nondegenerate (ZMod 2) GF128
  let bDual := Bform.dualBasis hnondeg monbijouBasis
  refine
    {
      size := card_gf128
      basis := monbijouBasis
      dual := bDual
      pairing := fun j ℓ => ?_ }
  have htr_alg : Frobenius.trace (bDual j * monbijouBasis ℓ) =
      algebraMap (ZMod 2) GF128 (Algebra.trace (ZMod 2) GF128 (bDual j * monbijouBasis ℓ)) := by
    rw [FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) GF128, finrank_gf128]
    have hcard2 : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
    rw [hcard2, ← Fin.sum_univ_eq_sum_range]
    unfold Frobenius.trace
    refine Finset.sum_congr rfl fun r _ => rfl
  rw [htr_alg]
  have happ : Algebra.trace (ZMod 2) GF128 (bDual j * monbijouBasis ℓ) = if j = ℓ then 1 else 0 := by
    have hd := Bform.apply_dualBasis_left hnondeg monbijouBasis j ℓ
    simpa [Bform, Algebra.traceForm_apply, eq_comm] using hd
  rw [happ]
  by_cases h : j = ℓ <;> simp [h]

end ConcreteBinaryTower
end Ironwood.Inner
