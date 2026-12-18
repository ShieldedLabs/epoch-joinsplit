import Review.CacheLaw
import Review.PrefixLaw

/-! The two searches use the actual cached oracle. Fix any previous
log, stamp and entry pin before drawing the private seeds. The observer
gets the inner proof and full bridge result, or a refusal, and can then
ask arbitrary further questions on that same oracle. -/
noncomputable section
namespace Review.Prefix
open DriftLab Ironwood Boundary Composition Fields Finset Privacy.RS Privacy.Bridge
open Privacy.RS.Concrete (scatter)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 500000
attribute [local irreducible] InnerSender.send InnerSender.simulate Batching.send Batching.simulate
attribute [local irreducible] Batching.nonces released Finset.expect
open Online

abbrev Output := InnerProof × Batching.Result
abbrev Observer := Option Output → Algo Online.Oracle Bool

variable (a : Stamp) (pin : EntryPin) {A : Type}
  (inner : Check Draw (InnerProof × A)) (bridge : A → Check Composition.Answer Batching.Result)

def program : Check Online.Oracle Output := do
  let (msg,z) ← atKey (.inner a pin) inner
  let r ← atKey (.bridge a pin) (bridge z)
  pure (msg,r)

variable (h : Online.Log) (after : Observer)

def observe (s : Check Online.Oracle Output) :=
  s.run.expect h fun l y => (after y).expect l fun _ yes => if yes then 1 else 0

private theorem scopedLog (c : Context) (s : Check (Reply c) A) (pay : Online.Log → A → ℝ) :
    released (atKey c s) pay = released s (fun l y => pay (liftLog c l) y) := by
  unfold released
  have aux {B : Type} (p : Algo (Reply c) B) (f : Online.Log → B → ℝ) :
      logged (scope c p) f = logged p fun l b => f (liftLog c l) b := by
    induction p generalizing f with
    | done => rfl
    | query i g ih =>
      rw [scope,logged,logged]
      apply expect_congr rfl
      intro y _
      exact ih y _
  exact aux s.run _

private def score : Score := fun l msg k r =>
  adjust h (liftLog (.inner a pin) l ++ liftLog (.bridge a pin) k) fun t =>
    (after (some (msg,r))).expect t (fun _ yes => if yes then 1 else 0) -
    (after none).expect t (fun _ yes => if yes then 1 else 0)

private theorem difference :
    observe h after (program a pin inner bridge) -
      (after none).expect h (fun _ yes => if yes then 1 else 0) =
    released inner fun l v => released (bridge v.2) (score a pin h after l v.1) := by
  rw [observe,centered]
  simp only [program,released_bind,released_pure,scopedLog,List.append_nil]
  rfl

variable (I : Circuit) (p : Placement.Checked) {n : ℕ} (w : R1CS.Witness n) (m : Masks)

def actual :=
  𝔼 r : Seeds, observe h after (program a pin (InnerSender.send I (p.rsBits w) r.1)
    (Batching.send Batching.nonces (p.layout.opening I (p.rsWord w r + scatter m))))

def ideal :=
  𝔼 y : Seeds, observe h after (program a pin (InnerSender.simulate I y.1)
    (fun t => Batching.simulate m Batching.nonces (t.plan I y.1) y.2))

/-- No bound on observer queries and no freshness hypothesis. The
commitment and entry evaluations are fixed inputs to this comparison. -/
theorem exactView {C : R1CS.ChipCircuit} (kernel : Certified C) (x : Security.Public)
    (wit : R1CS.Witness C.numWords) (covers : Placement.covers p.data C)
    (sat : C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor kernel.certificate.publicSize x) wit) :
    let J := binary kernel.dimensions x
    actual a pin h after J p wit m = ideal a pin h after J m := by
  intro J
  unfold actual ideal
  let b := (after none).expect h (fun _ yes => if yes then (1:ℝ) else 0)
  apply sub_left_injective (b := b)
  dsimp only
  rw [← Fintype.expect_const (ι := Seeds) b,← expect_sub_distrib,← expect_sub_distrib]
  simp only [b,difference]
  exact privacy p m kernel x wit covers sat (score a pin h after)

end Review.Prefix
