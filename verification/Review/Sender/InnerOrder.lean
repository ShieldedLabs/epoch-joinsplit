import Review.Sender.InnerRisk

/-! Count the occupied positions of an inner program. A program
covering [i,j) consumes exactly these tickets on every successful path
and can stop earlier only when a search runs out of nonces. -/
noncomputable section
namespace Review.InnerSender
open Drift Ironwood Boundary Inner InnerCheck Composition Check
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5000
set_option maxHeartbeats 350000
open Sender
attribute [local irreducible] seek
variable {A B C : Type} {i j k : ℕ}

/-- A schedule certificate for an ordinary oracle program. -/
inductive Runs {A : Type} : ℕ → ℕ → Check Draw A → Prop
  | done (i : ℕ) (x : A) : Runs i i (pure x)
  | step {B : Type} (q : Ticket B) (t : Fin 31) {j : ℕ} {f : Nonce × B → Check Draw A}
      (next : ∀ v, Runs (t.val+1) j (f v)) : Runs t.val j (seek q t >>= f)

private theorem assoc (p : Check Draw A) (k : A → Check Draw B) (f : B → Check Draw C) :
    ((p >>= k) >>= f) = (p >>= fun a => k a >>= f) := by
  change Check.bind (Check.bind p k) f = Check.bind p (fun a => Check.bind (k a) f)
  simp only [Check.bind,Algo.bind_assoc]
  congr 2
  funext a
  cases a <;> rfl

theorem Runs.bind {p : Check Draw A} {f : A → Check Draw B} (run : Runs i j p)
    (more : ∀ x, Runs j k (f x)) : Runs i k (p >>= f) := by
  induction run with
  | done _ x => exact more x
  | step q t next ih =>
    rw [assoc]
    exact .step q t (fun y => ih y more)

private def available (i : ℕ) (free : Masked → Prop) :=
  ∀ (k : Masked) (t : Fin 31) (j : Nonce), i ≤ t.val → k.publicKey.2 = tag t j → free k

private theorem distinct {p : Check Draw A} (run : Runs i j p)
    (free : Masked → Prop) (ready : available i free) : Sender.unique free p.run := by
  induction run generalizing free with
  | done => trivial
  | step q t next ih =>
    refine uniqueBind q t _ free (fun j => ready _ t j le_rfl rfl) ?_
    intro P keep y
    apply ih y
    intro k s j later eq
    apply keep k (ready k s j (by omega) eq)
    intro l hit
    have := (tag_injective (eq.symm.trans hit)).1
    omega

theorem Runs.unique {p : Check Draw A} (run : Runs i j p) :
    Sender.unique (fun _ => True) p.run := distinct run _ (by unfold available; intros; trivial)

private theorem Runs.le {p : Check Draw A} (run : Runs i j p) : i ≤ j := by
  induction run with
  | done => exact le_rfl
  | step q t next ih =>
    obtain ⟨x⟩ : Nonempty q.visible.shape.1 := by rw [q.visible.spec]; infer_instance
    exact Nat.le_of_succ_le (ih (⟨0,by decide⟩,cast (q.answer zeroPads).symm x))

theorem Runs.loss {p : Check Draw A} (run : Runs i j p) :
    risk p (fun _ => 0) + i * unitLoss ≤ j * unitLoss := by
  induction run with
  | done => rw [risk.pure,zero_add]
  | @step B q t j f next ih =>
    rw [risk.bind]
    obtain ⟨x⟩ : Nonempty q.visible.shape.1 := by rw [q.visible.spec]; infer_instance
    have ge := (next (⟨0,by decide⟩,cast (q.answer zeroPads).symm x)).le
    have h := bound q t (fun y => risk (f y) (fun _ => 0))
      (sub_nonneg.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ge) unitPos))
      (fun y => le_sub_iff_add_le.mpr (ih y))
    refine (add_le_add_left h _).trans ?_
    push_cast
    exact le_of_eq (by ring)

end Review.InnerSender
