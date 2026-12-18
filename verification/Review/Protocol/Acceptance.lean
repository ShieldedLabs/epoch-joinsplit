import Review.Protocol.Replay
import Review.Protocol.Fresh
import Review.Protocol.StageLoss
import Review.Outer.Refusal

/-! Refusal and rejection for one typed outer attempt. A single calculation
handles both events by changing only the observer of the private exit.
Publication never depends on that observer. -/
noncomputable section
namespace Review.Protocol.Honest
open Drift Binary Folding Ironwood Outer Inner Online Boundary Check Finset
open Sender (Test unitLoss unitPos plain plainBound)
open OuterProof (commit Tree FirstTree FirstResult Trials full fullDistinct fullEnough Enough
  independent stageLoss rawLoss scopedLoss loss refused)
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 1200000

theorem chain {A B C : Type} (p : Check Online.Oracle A)
    (f : A → Check Online.Oracle B) (g : B → Check Online.Oracle C) :
    ((p >>= f) >>= g) = (p >>= fun a => f a >>= g) := by
  simp only [Bind.bind,Check.bind,Algo.bind_assoc]
  congr 2
  funext x
  cases x <;> rfl

variable (test : Test Third.shape) {extra : ℝ} (avg : (𝔼 p, test.failure p) ≤ extra)
    (pos : 0 ≤ extra) (ids : Trials) (many : Enough ids)
    (w : Composition.Word) (claim : Stamp → EntryPin → Boundary.Claim)

attribute [local irreducible] Tree.build
include avg pos many in
theorem laterLoss (tree : FirstTree) (a : Stamp) (r : FirstResult) (h : Online.Log)
    (count : r.2.exit.count = First.shape.fresh 0) :
    loss (later ids w tree a r >>= fun z => require (test.valid z.2)) h ≤
      246 * unitLoss + extra := by
  simp only [later,commit,chain]
  apply rawLoss
  intro middle l
  refine stageLoss _ _ _ _ (d := 124 * unitLoss + extra) (by exact nofun)
    (fun y => good (plain Second.shape) y.result.exit) ?_ ?_
  · intro pay cap ok
    refine (nextLoss _ _ (by decide) _ _ _ _ _ _ many.2.2.2 count (plain Second.shape)
      (by decide) many.2.1 (plainBound _) (add_nonneg (mul_nonneg (by norm_num) unitPos) pos)
      pay cap ok).trans ?_
    norm_num [units,First.shape,First.schedule,Second.shape,Second.schedule,unitLoss]
    linarith
  intro y hy l
  apply rawLoss
  intro last l
  refine stageLoss _ _ _ _ (d := unitLoss) (by exact nofun)
    (fun z => good test z.result.exit) ?_ ?_
  · intro pay cap ok
    refine (nextLoss _ _ (by decide) _ _ _ _ _ _ many.2.2.2 hy.2 test (by decide) many.2.2.1
      avg unitPos pay cap ok).trans ?_
    norm_num [units,Second.shape,Second.schedule,Third.shape,unitLoss]
    linarith
  intro z hz l
  refine le_trans ?_ (terminalLoss (Link.splitColumn F 5 7 y.result.column) last
    z.result ids.link many.2.2.2)
  apply scopedLoss (.terminal a { a with root := middle.digest } { a with root := last.digest })
    (by exact nofun)
  rintro (_|x) _
  · exact le_rfl
  · change loss (require (test.valid z.result.exit)) _ ≤ 0
    simp only [loss,require,hz.1,ite_true,independent,refused,Option.elim_some,le_refl]

def penalty {A : Type} (_ : Online.Log) (out : Option (A × Terminal.Exit F)) : ℝ :=
  out.elim 1 fun z => if test.valid z.2 then 0 else 1

theorem observed {A : Type} (p : Check Online.Oracle (A × Terminal.Exit F)) (h : Online.Log) :
    independent p.run h (penalty test) =
      loss (p >>= fun z => require (test.valid z.2)) h := by
  unfold loss
  change _ = independent (p.run.bind _) _ _
  induction p.run generalizing h with
  | done y =>
    cases y with
    | none => rfl
    | some z =>
      by_cases good : test.valid z.2 <;>
        simp only [Algo.bind,independent,penalty,require,refused,Option.elim_some,good,
          ite_true,ite_false,Option.elim_none]
  | query k g ih => simp only [Algo.bind,independent,ih]

include avg pos many in
theorem attemptLoss (x : Security.Public) (d : Digest) (h : Online.Log) :
    independent (attempt ids w claim x d).run h (penalty test) ≤ 432 * unitLoss + extra := by
  rw [observed]
  simp only [attempt,firstTree,commit,send,chain]
  apply rawLoss
  intro tree l
  refine stageLoss _ _ _ _ (d := 246 * unitLoss + extra) (by exact nofun)
    (fun r => good (plain First.shape) r.2.exit) ?_ ?_
  · intro pay cap ok
    refine (firstLoss _ _ _ _ many.1 pay (add_nonneg (mul_nonneg (by norm_num) unitPos) pos)
      cap ok).trans ?_
    exact le_of_eq (by ring)
  intro r hr l
  exact laterLoss test avg pos ids many w tree _ r l hr.2

include avg pos in
theorem totalLoss (x : Security.Public) (h : Online.Log) :
    (𝔼 d, (attempt full w claim x d).run.expect h (penalty test)) ≤
      432 * unitLoss + extra + (h.length : ℝ) / 2^256 := by
  have diff := freshBound _ (attemptOnce full fullDistinct w claim x) h (fun _ => penalty test)
    (by
      rintro _ _ (_|z)
      · simp [penalty]
      simp only [penalty,Option.elim_some]
      split <;> simp)
  have bound := expect_le (univ_nonempty (α := Digest)) fun d _ =>
    attemptLoss test avg pos full fullEnough w claim x d h
  linarith only [bound,(abs_le.mp diff).2]

/-- Publication depends on the 414 outer field exclusions and 18 work
searches. The mask multiplier is supplied by the calling protocol. -/
theorem refusal (x : Security.Public) (h : Online.Log) :
    (𝔼 d, (prove full w claim x d).run.expect h refused) ≤
      432 / 2^128 + (h.length : ℝ) / 2^256 := by
  have bound := totalLoss (plain Third.shape) (plainBound _) le_rfl w claim x h
  rw [add_zero,unitLoss,mul_one_div] at bound
  refine le_trans ?_ bound
  apply expect_le_expect
  intro d _
  apply le_of_eq
  apply Algo.expect_bind_of_replay (attempt full w claim x d).run
  rintro _ (_|z) _
  · rfl
  · simp [penalty,plain]
    rfl

def HonestClaim :=
  ∀ (a : Stamp) (points : Pins F First.shape),
    let c := claim a ⟨points,fun i => eval (points i) w⟩
    c.holds w ∧ c.quadratic = 0

private theorem trueClaim (x : Security.Public) (h : Online.Log) (d : Digest)
    (honest : HonestClaim w claim) (z : Attempt)
    (sent : Pass h (attempt full w claim x d) z) :
    z.1.1.claim.holds w ∧ z.1.1.claim.quadratic = 0 := by
  simp only [attempt,send,pass_bind,pass_use,pass_pure] at sent
  obtain ⟨tree,_,r,firstHit,_,_,rfl⟩ := sent
  simp only [pass_key,initial,pass_bind,pass_pure] at firstHit
  obtain ⟨points,_,_,_,_,_,rfl⟩ := firstHit
  exact honest _ points

private def fail (_ : Online.Log) (out : Option Exits) : ℝ := if out.isSome then 0 else 1

theorem replayLoss {A : Type} (p : Check Online.Oracle (A × Terminal.Exit F))
    (check : A → Check Online.Oracle Exits) (h : Online.Log)
    (accepts : ∀ l a e, Pass l p (a,e) → Terminal.regular e → ∃ out, Pass l (check a) out) :
    ((p >>= fun z => pure z.1) >>= check).run.expect h
      (fun _ out => if out.isSome then 0 else 1) ≤ p.run.expect h (penalty Sender.solve) := by
  let q := fun y : Option (A × Terminal.Exit F) => match y with
    | none => Algo.done (O := Online.Oracle) (none : Option Exits)
    | some z => (check z.1).run
  have exec : ((p >>= fun z => pure z.1) >>= check).run =
      p.run.bind q := by
    rw [chain]
    change (p.run.bind _) = _
    apply congrArg (Algo.bind p.run)
    funext y
    cases y <;> rfl
  rw [exec]
  let f := fun l y => min ((q y).expect l fail) (penalty Sender.solve l y)
  refine le_trans (Algo.expect_bind_of_replay p.run q h fail f ?_).le
    (Algo.expect_mono _ _ _ _ (fun _ _ => min_le_right _ _))
  rintro t (_|⟨proof,e⟩) hit
  · exact (min_self _).symm
  apply Eq.symm
  apply min_eq_left
  by_cases reg : Terminal.regular e
  · obtain ⟨out,ok⟩ := accepts _ _ _ hit reg
    change (check proof).run.expect _ fail ≤ _
    rw [Algo.expect_of_replay _ _ (some out) ok]
    simp [penalty,Sender.solve,reg,fail]
  · have cap := (OuterProof.boundedDraws (check proof).run (h ++ t) fail
      (by intro l y; unfold fail; split <;> simp)).1.2
    simpa only [penalty,Option.elim_some,Sender.solve,reg,ite_false] using cap

/-- A singular exit is charged only here. Acceptance runs the public
verifier on the same oracle and the same proof returned by the sender. -/
theorem completeness (x : Security.Public) (h : Online.Log) (honest : HonestClaim w claim) :
    (𝔼 d, (prove full w claim x d >>= fun z => verifier basis z.1 z.2).run.expect h
      (fun _ out => if out.isSome then 0 else 1)) ≤
      656 / 2^128 + (h.length : ℝ) / 2^256 := by
  have bound := totalLoss Sender.solve Sender.solveBound (by positivity) w claim x h
  rw [show 432 * unitLoss + 224 / 2^128 = 656 / 2^128 by norm_num [unitLoss]] at bound
  refine le_trans ?_ bound
  apply expect_le_expect
  intro d _
  apply replayLoss (attempt full w claim x d)
  rintro l ⟨s,proof⟩ e hit reg
  obtain ⟨valid,lin⟩ := trueClaim w claim x l d honest _ hit
  exact replay full w claim x d l s proof e hit valid lin reg

end Review.Protocol.Honest
