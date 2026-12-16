module
public import Ironwood.Composition.Bridge
import Mathlib.Tactic.Positivity

/-! A failed implication pays for itself at the exact query that
broke it. This accounts for speculative transcripts in any order. -/
@[expose] public section
noncomputable section
namespace Ironwood.Composition
open DriftLab Ironwood.Inner
open scoped Classical

def price : Key → ℝ
  | .respond _ | .mix _ => 1 / 2^128
  | .weights _ => 0
  | .mask .. => 1 / (256 * 2^128)

variable (w : Opening)

private theorem impossible {A : Type} [Fintype A] [Nonempty A] :
    DriftLab.Coding.chance (fun _ : A => False) ≤ 0 := by
  simp [DriftLab.Coding.chance]

theorem mean (k : Key) : DriftLab.Coding.chance (w.exceptional k) ≤ price k := by
  rw [DriftLab.Coding.chance_eq]
  cases k with
  | respond z =>
    change (↑(Finset.univ.filter (w.badResponse z)).card : ℝ) / Fintype.card GF128 ≤ 1 / 2^128
    rw [card_gf128,Nat.cast_pow,Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (by exact_mod_cast w.response_count z) (by positivity)
  | mix v =>
    change (↑(Finset.univ.filter (w.badMix v)).card : ℝ) /
      Fintype.card (GF128 × GF128) ≤ 1 / 2^128
    rw [Fintype.card_prod,card_gf128,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have le := w.mix_count v
    rw [card_gf128] at le
    calc
      _ ≤ (2:ℝ)^128 / (2^128 * 2^128) :=
        div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity)
      _ = _ := by rw [← div_div,div_self (by positivity)]
  | weights i =>
    rw [← DriftLab.Coding.chance_eq]
    exact impossible (A := Answer (.weights i))
  | mask b _ =>
    change (↑(Finset.univ.filter (w.badMask b)).card : ℝ) /
      Fintype.card (Fin 256 × GF128) ≤ 1 / (256 * 2^128)
    rw [Fintype.card_prod,card_gf128,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (by exact_mod_cast w.mask_count b) (by positivity)

def bridgeLoss : Loss Answer price where
  value e := if w.exceptional e.input e.output then 1 else 0
  nonneg _ := by split <;> simp
  mean := mean w

structure Passed (l : Log Answer) (b : Batch) (nonce : UInt32) (alpha : GF128) : Prop where
  respond : l.lookup (.respond b.response.plan) = some b.response.u
  nonzero : b.response.u ≠ 0
  mix : l.lookup (.mix b.response) = some (b.a,b.d)
  mask : l.lookup (.mask b nonce) = some (0,alpha)
  active : alpha ≠ 0

variable {l : Log Answer} {b : Batch} {nonce : UInt32} {alpha : GF128}

theorem bridge (run : Passed l b nonce alpha) (ok : w.final b alpha = 0)
    (small : (bridgeLoss w).account.value l < 1) :
    ∑ i, b.response.plan.coeff i * w.words i = (output b.response.plan w.pads).value := by
  have safe {k : Key} {x : Answer k} (hit : l.lookup k = some x) : ¬w.exceptional k x := by
    intro bad
    have h := (bridgeLoss w).single (Log.mem_of_lookup hit)
    exact small.not_ge (by simpa only [bridgeLoss,ite_eq_left bad] using h)
  have mixed : w.mixed b.response b.a b.d = 0 :=
    Classical.byContradiction fun bad => safe run.mask ⟨rfl,bad,ok⟩
  have shifted : w.shifted b.response.plan b.response.u = 0 :=
    Classical.byContradiction fun bad => safe run.mix ⟨bad,mixed⟩
  exact (w.equation _).mp (Classical.byContradiction fun bad => safe run.respond ⟨bad,shifted⟩)

end Ironwood.Composition
