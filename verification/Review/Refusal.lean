import Review.Games
import Review.StageRisk

/-! Compose local bounds through the shared log. Raw queries retain
their usual lookup rule. No probability is charged for a commitment. -/
noncomputable section
namespace Review.OuterProof
open DriftLab Ironwood Boundary Check Online Outer Inner Sender Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 1200000

variable {A B : Type}

def refused (_ : Online.Log) (y : Option A) : ℝ := y.elim 1 fun _ => 0

private def loss (p : Check Online.Oracle A) (h : Online.Log) :=
  independent p.run h refused

private theorem cap (p : Check Online.Oracle A) (h : Online.Log) : loss p h ≤ 1 := by
  unfold loss
  induction p.run generalizing h with
  | done y => cases y <;> simp [independent,refused]
  | query k f ih =>
    rw [independent]
    split
    · cases h.lookup k with
      | some y => exact ih y _
      | none => exact expect_le univ_nonempty fun y _ => ih y _
    · exact expect_le univ_nonempty fun y _ => ih y _

private theorem mapLoss (p : Check Online.Oracle A) (f : A → B) (h : Online.Log) :
    loss (p >>= fun a => pure (f a)) h = loss p h := by
  unfold loss
  change independent (p.run.bind _) _ _ = _
  induction p.run generalizing h with
  | done y => cases y <;> rfl
  | query k g ih =>
    simp only [Algo.bind,independent,ih]

private theorem rawLoss (p : Algo (Online.Reply .raw) A) (f : A → Check Online.Oracle B)
    (h : Online.Log) {b : ℝ} (rest : ∀ x l, loss (f x) l ≤ b) :
    loss (useAlgo (scope .raw p) >>= f) h ≤ b := by
  induction p generalizing h with
  | done a => exact rest a h
  | query k g ih =>
    simp only [loss,scope,Check.useAlgo,Bind.bind,Check.bind,Algo.bind,independent,branch,ite_true]
    cases h.lookup ⟨.raw,k⟩ with
    | some y => exact ih y _
    | none => exact expect_le univ_nonempty fun y _ => ih y _

private theorem scopedLoss (c : Context) (structured : branch c ≠ none)
    (p : Algo (Online.Reply c) A) (f : A → Algo Online.Oracle (Option B))
    (h : Online.Log) (pay : A → ℝ) (rest : ∀ y l, independent (f y) l refused ≤ pay y) :
    independent ((scope c p).bind f) h refused ≤ mean p pay := by
  induction p generalizing h with
  | done y => exact rest y _
  | query k g ih =>
    rw [scope,Algo.bind,independent,ite_eq_right structured,mean]
    exact expect_le_expect (fun y _ => ih y _)

private theorem stageLoss (c : Context) (p : Check (Online.Reply c) A)
    (f : A → Check Online.Oracle B) (h : Online.Log) {bound d : ℝ}
    (structured : branch c ≠ none) (good : A → Prop)
    (localBound : ∀ pay : A → ℝ, (∀ z, pay z ≤ 1) → (∀ z, good z → pay z ≤ d) →
      risk p pay ≤ bound)
    (rest : ∀ z, good z → ∀ l, loss (f z) l ≤ d) :
    loss (atKey c p >>= f) h ≤ bound := by
  let pay := fun z => if good z then min 1 d else 1
  refine le_trans ?_ (localBound pay (by intro z; unfold pay; split <;> simp) (by intro z hz; simp [pay,hz]))
  apply scopedLoss c structured p.run
  rintro (_|z) l
  · exact le_rfl
  · change loss (f z) l ≤ pay z
    unfold pay
    split
    · exact le_min (cap _ _) (rest z (by assumption) _)
    · exact cap _ _

private def Enough (ids : Trials) :=
  2^First.shape.workBits * 128 ≤ ids.first.length ∧
  2^Second.shape.workBits * 128 ≤ ids.second.length ∧
  2^Third.shape.workBits * 128 ≤ ids.third.length ∧
  2^queryBits * 128 ≤ ids.link.length

private theorem fullEnough : Enough full := by
  simp only [Enough,full,List.length_finRange,Link.trials,List.length_map]
  decide

variable (ids : Trials) (enough : Enough ids) (w : Composition.Word)
  (claim : Stamp → EntryPin → Boundary.Claim)

attribute [local irreducible] Tree.build
include enough

-- Work in units of 2⁻¹²⁸. The terminal search costs one. The third
-- stage adds two link searches, ten fold losses and 224 for the solve.
-- The second adds two searches and eight fold losses. The first adds eight.
private theorem laterLoss (tree : FirstTree) (a : Stamp) (r : FirstResult) (h : Online.Log)
    (nz : (plain First.shape).ready r.2.exit) :
    loss (afterFirst ids w tree a r) h ≤ 247 * unitLoss := by
  dsimp only [afterFirst,commit]
  refine rawLoss _ _ _ ?_
  intro middle l
  refine stageLoss _ _ _ _ (d := 237 * unitLoss) (by exact nofun)
    (fun y => (plain Second.shape).ready y.result.exit) ?_ ?_
  · intro pay cap ok
    refine (nextRisk _ _ _ _ _ _ enough.2.2.2 nz.2 (plain Second.shape) (by decide)
      enough.2.1 (plainBound _) (mul_nonneg (by norm_num) unitPos) pay cap ok).trans ?_
    norm_num [Second.schedule,Second.shape,unitLoss]
  intro y yOk l
  refine rawLoss _ _ _ ?_
  intro last l
  refine stageLoss _ _ _ _ (d := unitLoss) (by exact nofun)
    (fun z => solve.ready z.result.exit) ?_ ?_
  · intro pay cap ok
    refine (nextRisk _ _ _ _ _ _ enough.2.2.2 yOk.2 solve (by decide)
      enough.2.2.1 solveBound unitPos pay cap ok).trans ?_
    norm_num [Third.shape,unitLoss]
  intro z zOk l
  refine le_trans ?_ (terminalRisk (Link.splitColumn GF128 5 7 y.result.column) last
    z.result ids.link enough.2.2.2 zOk)
  apply scopedLoss (.terminal a { a with root := middle.digest } { a with root := last.digest })
    (by exact nofun)
  rintro (_|x) _
  · exact le_rfl
  · exact le_rfl

private theorem sendLoss (tree : FirstTree) (a : Stamp) (h : Online.Log) :
    loss (send ids w claim tree a) h ≤ 255 * unitLoss := by
  change loss (atKey (.first a) (localFirst ids.first w claim a) >>= fun r => do
    let p ← afterFirst ids w tree a r
    pure (⟨a,claim a r.1⟩,p) : Check Online.Oracle (Statement × Proof)) h ≤ _
  refine stageLoss _ _ _ _ (d := 247 * unitLoss) (by exact nofun)
    (fun r => (plain First.shape).ready r.2.exit) ?_ ?_
  · intro pay cap ok
    rw [risk,localFirst,mean]
    apply expect_le univ_nonempty
    intro points _
    change risk (_ >>= _) pay ≤ _
    simp only [risk.bind,risk.pure]
    refine (startRisk Routes.Closed (plain First.shape) ids.first (by decide) enough.1
      _ _ _ _ _ (mul_nonneg (by norm_num : (0:ℝ) ≤ 247) unitPos)
      (fun _ => cap _) (fun _ hz => ok _ hz)).trans ?_
    simp only [Test.failure,plain,not_true_eq_false,ite_false]
    norm_num [First.schedule,First.shape,unitLoss]
  intro r good l
  rw [mapLoss]
  exact laterLoss ids enough w tree a r l good

private theorem proveLoss (x : Security.Public) (h : Online.Log) (d : Digest) :
    independent (prove ids w claim x d).run h refused ≤ 255 * unitLoss := by
  dsimp only [prove,firstTree,commit]
  exact rawLoss _ _ _ fun _ _ => sendLoss ids enough w claim _ _ _

omit enough in
theorem independentRefusal (x : Security.Public) (h : Online.Log) (d : Digest) :
    independent (prove full w claim x d).run h refused ≤ 255 / 2^128 := by
  simpa only [unitLoss,mul_one_div] using proveLoss full fullEnough w claim x h d

omit enough in
/-- The bound holds even when the public claim is false. It measures
the sender returning none, before asking whether the verifier accepts. -/
theorem refusal (x : Security.Public) (h : Online.Log) :
    (𝔼 d, (prove full w claim x d).run.expect h refused) ≤
      255 / 2^128 + (h.length : ℝ) / 2^256 := by
  have diff := challengesBound w claim x h (fun _ => refused) (by
    intro _ _ y
    cases y <;> simp [refused])
  have avg := expect_le (univ_nonempty (α := Digest))
    (fun d _ => independentRefusal w claim x h d)
  linarith only [avg, (abs_le.mp diff).2]

omit enough in
/-- The statement selected on release comes from the honest entry values.
Nothing is required of the claim on impossible inputs. -/
private theorem released (x : Security.Public) (d : Digest) (h : Online.Log) (s : Statement) (p : Proof)
    (sent : Pass h (prove ids w claim x d) (s,p)) :
    ∃ points, s.claim = claim s.first ⟨points,fun i => Binary.eval (points i) w⟩ := by
  simp only [prove,send,pass_bind,pass_use,pass_pure,Prod.mk.injEq] at sent
  obtain ⟨tree,_,r,firstHit,_,_,rfl,rfl⟩ := sent
  have seen := (firstTrace ids.first w claim _ h r firstHit).1
  rw [entry,Algo.replay,Option.bind_eq_some_iff] at seen
  obtain ⟨points,_,out⟩ := seen
  rw [Algo.replay,Option.some.injEq] at out
  refine ⟨points,?_⟩
  dsimp only
  rw [← out]
  rfl

omit enough in
theorem honestReplay (x : Security.Public) (h : Online.Log) (d : Digest) (s : Statement) (p : Proof)
    (honest : ∀ (a : Stamp) (points : Pins GF128 First.shape),
      let c := claim a ⟨points,fun i => Binary.eval (points i) w⟩
      c.holds w ∧ c.quadratic = 0)
    (hit : Pass h (prove full w claim x d) (s,p)) :
    ∃ out, Pass h (verifier s p) out := by
  obtain ⟨points,eq⟩ := released full w claim x d h s p hit
  have valid : s.claim.holds w ∧ s.claim.quadratic = 0 := by
    rw [eq]
    exact honest s.first points
  exact replay full w claim x d h s p hit valid.1 valid.2

omit enough in
/-- One complete attempt on a single typed oracle. Refusal and rejection
are counted together. The bound is uniform in the prior query history. -/
theorem completeness (x : Security.Public) (h : Online.Log)
    (honest : ∀ (a : Stamp) (points : Pins GF128 First.shape),
      let c := claim a ⟨points,fun i => Binary.eval (points i) w⟩
      c.holds w ∧ c.quadratic = 0) :
    (𝔼 d, (prove full w claim x d >>= fun z => verifier z.1 z.2).run.expect h
      (fun _ out => if out.isSome then 0 else 1)) ≤
      255 / 2^128 + (h.length : ℝ) / 2^256 := by
  refine le_trans ?_ (refusal w claim x h)
  apply expect_le_expect
  intro d _
  apply le_of_eq
  apply Algo.expect_bind_of_replay (prove full w claim x d).run
  rintro t (_|⟨s,p⟩) hit
  · rfl
  obtain ⟨out,ok⟩ := honestReplay w claim x (h ++ t) d s p honest hit
  exact Algo.expect_of_replay (verifier s p).run _ (some out) ok
    (fun _ y => if y.isSome then 0 else 1)

end Review.OuterProof
