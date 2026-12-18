import Review.Protocol.Folds
import Review.Outer.StageRisk
import Review.Challenges.TestBound

/-! Local loss of the live guards and the nonce searches. Only the
last round needs a terminal test. That test can be trivial (publication)
or regularity (acceptance), without changing the sender. -/
noncomputable section
namespace Review.Protocol.Honest
open Drift Binary Folding Ironwood Outer Inner Boundary Finset
open Sender (Test unitLoss unitPos searchLoss)
open Fields.Tests (Bound miss)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

variable {k m n : ℕ}

theorem suffixLoss (width : ℕ) (fit : width ≤ m) :
    Bound (fun p : Fin k → Point F m n => suffix width p) (k*width) := by
  have h := Bound.all (fun i : Fin k => fun p : Fin k → Point F m n =>
      ∀ j : Fin width, (p i).2 ⟨m-width+j.val,by omega⟩ ≠ 1)
    (fun i => Bound.atIndex (D := fun _ => Point F m n) i
      ((Bound.all (fun j : Fin width => fun z : Fin m → F =>
          z ⟨m-width+j.val,by omega⟩ ≠ 1)
        (fun j => Bound.atIndex (D := fun _ => F) _ (Bound.avoid 1))).right))
  rw [Fintype.card_fin,Fintype.card_fin,mul_one] at h
  refine h.weaken ?_
  intro p ok i j lo
  have eq : (⟨m-width+(j.val-(m-width)),by omega⟩ : Fin m) = j := Fin.ext (by simp; omega)
  have hit := ok i ⟨j.val-(m-width),by omega⟩
  exact eq ▸ hit

private theorem avoid (l : List F) : Bound (fun r => r ∉ l) l.length := by
  induction l with
  | nil => simp [Bound,miss]
  | cons a l ih =>
    rw [List.length_cons]
    exact (ih.both (Bound.avoid a)).weaken (by simp [and_comm])

theorem guardedMean {A : Type} [Fintype A] {ok : A → Prop} {cost : ℕ}
    (guarded : Bound ok cost) (pay rest : A → ℝ) (pos : ∀ x, 0 ≤ rest x)
    (cap : ∀ x, pay x ≤ 1) (step : ∀ x, ok x → pay x ≤ rest x) :
    (𝔼 x, pay x) ≤ cost * unitLoss + 𝔼 x, rest x := by
  unfold Bound at guarded
  rw [unitLoss,mul_one_div]
  refine le_trans ?_ (add_le_add_left guarded _)
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro x _
  by_cases good : ok x
  · simpa [miss,good] using step x good
  simpa [miss,good] using (cap x).trans (le_add_of_nonneg_right (pos x))

/-- Charge the winning scalar once, irrespective of which nonce won. -/
private theorem closeLoss {W : Type} [Fintype W] [Nonempty W]
    (l : List F) (pay : F × W → ℝ) {b : ℝ} (pos : 0 ≤ b) (cap : ∀ z, pay z ≤ 1)
    (ok : ∀ r w, r ≠ 0 ∧ r ≠ 1 ∧ r ∉ l → pay (r,w) ≤ b) :
    (𝔼 z, pay z) ≤ ((1+(1+l.length) : ℕ) : ℝ) * unitLoss + b := by
  have test := ((Bound.avoid 0).both ((Bound.avoid 1).both (avoid l))).left (B := W)
  simpa only [Fintype.expect_const] using
    guardedMean test pay (fun _ => b) (fun _ => pos) cap (fun z => ok z.1 z.2)

variable {s : Shape} {D : Type} (O : D → Type)
  [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]

def units (s : Shape) (width : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, pending => s.fresh n * width + (1 + (1 + (1 + pending)) + units s width n (s.fresh n))

def good (test : Test s) (x : State F s 0) := test.valid x ∧ x.count = s.fresh 0

private def finalRisk (test : Test s) (pins : Pins F s) : (n : ℕ) → Points F s n → ℝ
  | 0, p => if ¬test.good pins p then 1 else 0
  | _+1, _ => test.failure pins

theorem roundsLoss (width : ℕ) (fit : width ≤ s.m) (test : Test s) (ids : List (Nonce s))
    (many : 2^s.workBits * 128 ≤ ids.length) (x : State F s (n+1))
    (t : Table F s.m (n+1)) (l : List F) (pay : Sender.Result s (n+1) → ℝ)
    {b : ℝ} (pos : 0 ≤ b) (cap : ∀ z, pay z ≤ 1) (ok : ∀ z, good test z.exit → pay z ≤ b) :
    risk (rounds O width ids (n+1) x t l) pay ≤
      units s width (n+1) l.length * unitLoss + test.failure (fun i => (x.pins i).point) + b := by
  induction n using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    let rest := units s width n (s.fresh n) * unitLoss
    have nn : 0 ≤ rest := mul_nonneg (by positivity) unitPos
    let last := finalRisk test (fun i => (x.pins i).point) n
    have lastPos (p) : 0 ≤ last p := by
      cases n <;> dsimp only [last,finalRisk]
      · split <;> simp
      exact test.nonneg _
    have lastMean : (𝔼 p, last p) = test.failure (fun i => (x.pins i).point) := by
      cases n
      · rfl
      exact Fintype.expect_const _
    rw [rounds,risk.bind,risk.ask]
    let cost := ((1+(1+l.length) : ℕ) : ℝ) * unitLoss
    have cp : 0 ≤ cost := mul_nonneg (by positivity) unitPos
    refine le_trans (guardedMean (suffixLoss width fit) _
      (fun p => unitLoss + (cost + (rest + last p + b)))
      (fun p => add_nonneg unitPos (add_nonneg cp (add_nonneg (add_nonneg nn (lastPos p)) pos)))
      (fun _ => risk.le_one _ cap) ?_) ?_
    · intro p valid
      rw [risk.bind,risk.guard _ valid,risk.bind,Sender.work]
      let _ : Nonempty (Weights F n (s.fresh n)) := by cases n <;> simp only [Weights] <;> infer_instance
      let _ : Fintype (Weights F n (s.fresh n)) := by cases n <;> simp only [Weights] <;> infer_instance
      refine le_trans (risk.find _ _ _ _ (add_nonneg cp (add_nonneg (add_nonneg nn (lastPos p)) pos)) ?_)
        (add_le_add_left (searchLoss many) _)
      intro i
      refine closeLoss l _ (add_nonneg (add_nonneg nn (lastPos p)) pos) (fun _ => risk.le_one _ cap) ?_
      intro r w h
      rw [risk.bind,risk.guard _ h]
      cases n with
      | zero =>
        simp only [rounds,risk.bind,risk.pure,rest,units,Nat.cast_zero,zero_mul,zero_add,last,finalRisk]
        split
        · exact (cap _).trans (le_add_of_nonneg_right pos)
        · rename_i valid
          simp only [zero_add]
          exact ok _ ⟨test.final x (Wire.header x t).packet p (answer p t) (0,r,w)
            (not_not.mp valid),rfl⟩
      | succ n =>
        simp only [risk.bind,risk.pure]
        have len : (heads p).length = s.fresh (n+1) := List.length_ofFn
        unfold rest
        conv_rhs => lhs; lhs; lhs; arg 1; rw [← len]
        exact ih n (by omega) _ _ _ _ (fun _ => cap _) (fun z hz => ok _ hz)
    · simp only [expect_add_distrib,Fintype.expect_const,lastMean,cost,rest,units,Nat.cast_add,
        Nat.cast_one]
      exact le_of_eq (by ring)

end Review.Protocol.Honest
