import Review.Commitment.ForestBudget

/-! On a protected field view, simulate all three cached trees and
the full field disclosure using any public solution of the equation.
The observer can query the very same block compression oracle. -/
noncomputable section
namespace Review.Forest
open Drift Ironwood Inner Privacy.RS Commitment Finset
open Drift.Probability (Draw)
open scoped Classical BigOperators
set_option maxRecDepth 6000
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 240000

variable {Y : Type} [AddCommGroup Y] [Module F Y] (h : History) (p : Tape Y)
  (D : Observe Y) (x z : Composition.Word)

def actual := (real p x D).expect h fun _ b => if b then 1 else 0

def ideal :=
  𝔼 coins, (simulate p z D coins).expect h fun _ b => if b then (1:ℝ) else 0

def masked := (Draw.uniform Masks).mean fun m => actual h p D (x + p.scatter m)
def fromPublic := (Draw.uniform Masks).mean fun m => ideal h p D (z + p.scatter m)

def error (q : ℕ) :=
  (((q + 2^23 : ℕ) : ℝ) / 2^384) + Raw.fee (q + 2^24)

theorem positive (q : ℕ) : 0 ≤ error q := by unfold error Raw.fee; positivity

private theorem feeMono {n m : ℕ} (le : n ≤ m) : Raw.fee n ≤ Raw.fee m := by
  unfold Raw.fee
  gcongr

theorem secretCard : (Fintype.card Secret : ℝ) = 2^384 := by
  have triple (K : Type) [Fintype K] (size : Fintype.card K = 2^128) :
      (Fintype.card (Fin 3 → K) : ℝ) = 2^384 := by
    rw [Fintype.card_fun,Fintype.card_fin,size,← pow_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact triple GF128 card_gf128

private theorem cost (q : ℕ) :
    ((q + 2^23 : ℕ) : ℝ) / Fintype.card Secret + Raw.fee (q + 2^23 + (leaves p).extra) ≤ error q := by
  unfold error
  rw [secretCard]
  have limit (a b : ℕ) (ha : a ≤ b) : q + b + a ≤ q + (b+b) := by omega
  exact add_le_add_right (feeMono (limit _ _ (extra p))) _

variable (clean : h.Clean) (safe : Safe LaneCodec.iv h)
include clean safe

private theorem compare {q : ℕ} (cap : Limited q D)
    (v : Secret → Composition.Word) (eq : p.view x = p.view z)
    (hv : ∀ a, p.view (v a) = 0)
    (m₁ : p.first.Moves v) (m₂ : p.middle.Moves v) (m₃ : p.last.Moves v) :
    |(Draw.uniform Secret).mean (fun c => actual h p D (x + v c)) - ideal h p D z| ≤ error (h.length + q) := by
  have uniform (g : Secret → ℝ) : (Draw.uniform Secret).mean g = 𝔼 r, g r := by
    rw [Draw.mean_uniform,expect_eq_sum_div_card,card_univ]
  have repl (r : Secret) (t : Raw.Oracle) :=
    coupled p z D t (x + v r) (by rw [map_add,hv,add_zero,eq])
  rw [uniform]
  unfold actual
  simp_rw [Raw.law,repl]
  unfold ideal
  have le := (leaves p).hide (fun r => data p (x + v r))
    (distinct p x v m₁ m₂ m₃) h clean (simulate p z D) _ (simBound p z D cap)
  have ok : Raw.bad (leaves p).iv h = 0 := ite_eq_left safe
  rw [ok,zero_add,← Nat.add_assoc h.length q] at le
  exact le.trans (cost p (h.length + q))

theorem between (move : p.Protected)
    (cover : ∃ w, p.view (p.scatter w) = p.view x - p.view z)
    {q : ℕ} (cap : Limited q D) :
    |masked h p D x - fromPublic h p D z| ≤ error (h.length + q) :=
  p.translate x z move cover (actual h p D) (ideal h p D) (fun a b => compare h p D a b clean safe cap)

end Review.Forest
