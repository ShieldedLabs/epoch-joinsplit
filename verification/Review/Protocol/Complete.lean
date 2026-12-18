import Review.Protocol.Session

/-! Acceptance of the same Recovery verifier used for extraction.
One initial state pays for freshness across the entire computation. -/
noncomputable section
namespace Review.Protocol.Recovery
open Drift Ironwood Boundary Check Composition Outer Online Finset
open OuterProof (full fullEnough fullDistinct Enough FirstTree entry loss stageLoss rawLoss
  refused independent boundedDraws)
open Sender (Test unitLoss unitPos plain)
open Honest (penalty chain)
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 380000

variable (L : Layout) (I : Circuit) (w : Word) (make : Attempt.InnerProgram)
    (test : Test Third.shape) {extra : ℝ} (avg : (𝔼 p, test.failure p) ≤ extra)
    (pos : 0 ≤ extra)

attribute [local irreducible] OuterProof.Tree.build Finset.expect

include avg pos in
private theorem finishLoss (tree : FirstTree) (a : Stamp) (pin : EntryPin) (m : InnerProof)
    (r : Batching.Result) (h : Online.Log) (ok : suffix 9 pin.points) :
    loss (finish L I w tree a pin m r >>= fun z => require (test.valid z.2)) h ≤
      414 * unitLoss + extra := by
  simp only [finish,chain]
  rw [show require (O := Online.Oracle) (suffix 9 pin.points) = pure () from by
    simp only [require,ite_eq_left ok]; rfl]
  refine stageLoss _ _ _ _ (d := 246 * unitLoss + extra) (by exact nofun)
    (fun y => Honest.good (plain First.shape) y.exit) ?_ ?_
  · intro pay cap next
    refine (Honest.startLoss Routes.Closed 9 (by decide) (plain First.shape) full.first
      (by decide) fullEnough.1 _ _ _ _ _ _ (add_nonneg (mul_nonneg (by norm_num) unitPos) pos)
      cap next).trans ?_
    simp only [Test.failure,plain,not_true_eq_false,ite_false]
    norm_num [Honest.units,First.schedule,First.shape,unitLoss]
    linarith
  intro y hy l
  exact Honest.laterLoss test avg pos full fullEnough w tree a (pin,y) l hy.2

private theorem innerLoss (pay : InnerProof × Plan → ℝ) {b : ℝ}
    (positive : 0 ≤ b) (ok : ∀ z, pay z ≤ b) :
    risk make pay ≤ risk make (fun _ => 0) + b := by
  unfold risk
  induction make.run with
  | done y =>
    cases y with
    | none => exact le_add_of_nonneg_right positive
    | some z => simpa only [mean,Option.elim_some,zero_add] using ok z
  | query k f ih =>
    simp only [mean]
    refine (expect_le_expect fun i _ => ih i).trans ?_
    rw [expect_add_distrib,Fintype.expect_const]

private theorem entryLoss (a : Stamp) (h : Online.Log) (f : EntryPin → Check Online.Oracle Unit)
    {b : ℝ} (positive : 0 ≤ b) (rest : ∀ p l, suffix 9 p.points → loss (f p) l ≤ b) :
    loss (useAlgo (entry w a) >>= f) h ≤ 18 * unitLoss + b := by
  unfold loss
  dsimp only [entry,Check.useAlgo,Bind.bind,Check.bind,Algo.bind]
  rw [independent,ite_eq_right (show OuterProof.branch (.first a) ≠ none from nofun)]
  refine le_trans (Honest.guardedMean (Honest.suffixLoss 9 (by decide : 9 ≤ First.shape.m))
    _ (fun _ => b) (fun _ => positive) ?_ (fun _ good => rest _ _ good)) ?_
  · intro points
    exact (boundedDraws _ _ refused (by intro l y; cases y <;> simp [refused])).2.2
  · rw [Fintype.expect_const]
    norm_num [First.shape,First.schedule]

include avg pos in
private theorem sendLoss (tree : FirstTree) (a : Stamp) (h : Online.Log) :
    loss (Attempt.send L I w make (finish L I w) tree a >>= fun z => require (test.valid z.2)) h ≤
      risk make (fun _ => 0) + 435 * unitLoss + extra := by
  simp only [Attempt.send,chain]
  have nn : 0 ≤ risk make (fun _ => 0) := by
    unfold risk
    induction make.run with
    | done y => cases y <;> simp [mean]
    | query k f ih => exact expect_nonneg (fun i _ => ih i)
  rw [show risk make (fun _ => 0) + 435 * unitLoss + extra =
    18 * unitLoss + (risk make (fun _ => 0) + (417 * unitLoss + extra)) by ring]
  have b := add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 417) unitPos) pos
  refine entryLoss _ _ _ _ (add_nonneg nn b) ?_
  intro pin l valid
  refine stageLoss _ _ _ _ (d := 417 * unitLoss + extra) (by exact nofun) (fun _ => True) ?_ ?_
  · intro pay _ ok
    exact innerLoss _ _ b (fun z => ok z trivial)
  rintro ⟨m,z⟩ _ l
  refine stageLoss _ _ _ _ (d := 414 * unitLoss + extra) (by exact nofun) (fun _ => True) ?_ ?_
  · intro pay _ ok
    refine (Batching.bound _ _ _ (add_nonneg (mul_nonneg (by norm_num) unitPos) pos)
      (fun r => ok r trivial)).trans ?_
    exact le_of_eq (by ring)
  exact fun r _ l => finishLoss L I w test avg pos tree a _ m r l valid

include avg pos in
theorem attemptLoss (x : Security.Public) (d : Digest) (h : Online.Log) :
    independent (attempt L I w make x d).run h (penalty test) ≤
      risk make (fun _ => 0) + 435 * unitLoss + extra := by
  rw [Honest.observed]
  simp only [attempt,Honest.firstTree,OuterProof.commit,chain]
  exact rawLoss _ _ _ fun _ _ => sendLoss L I w make test avg pos _ _ _

include avg pos in
theorem totalLoss (unique : Sender.unique (fun _ => True) make.run)
    (x : Security.Public) (h : Online.Log) :
    (𝔼 d, (attempt L I w make x d).run.expect h (penalty test)) ≤
      risk make (fun _ => 0) + 435 * unitLoss + extra + (h.length : ℝ) / 2^256 := by
  have diff := Honest.freshBound (fun d => (attempt L I w make x d).run)
    (oncePerKey L I w make x unique) h (fun _ => penalty test)
    (by
      rintro _ _ (_|z)
      · simp [penalty]
      simp only [penalty,Option.elim_some]
      split <;> simp)
  refine (sub_le_iff_le_add'.mp (abs_le.mp diff).2).trans (add_le_add_left ?_ _)
  apply expect_le univ_nonempty
  intro d _
  exact attemptLoss L I w make test avg pos x d h

open Privacy.RS.Concrete (scatter)
variable {C : R1CS.ChipCircuit} (dims : Dimensions C)

def sender (p : Placement.Checked) (x : Security.Public) (v : R1CS.Witness C.numWords)
    (r : Privacy.Bridge.Seeds) (m : Privacy.RS.Masks) :=
  let circuit := binary dims x
  prove p.layout circuit (p.rsWord v r + scatter m) (InnerSender.send circuit (p.rsBits v) r.1) x

/-- Both rates hold for each choice of honest witness values, pads and
masks. Only the trial state and fresh oracle replies are averaged. -/
def Complete (width : C.publicWords = 26) : Prop :=
  ∀ (p : Placement.Checked) (x : Security.Public) (v : R1CS.Witness C.numWords),
    Placement.covers p.data C →
    C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor width x) v →
    ∀ r m (h : Online.Log),
      let run := sender dims p x v r m
      (𝔼 d, (run d).run.expect h refused) ≤ 466 / 2^128 + (h.length : ℝ) / 2^256 ∧
      (𝔼 d, (run d >>= fun z => verify (key dims) p.layout (x,z.1) z.2).run.expect h
        (fun _ out => if out.isSome then 0 else 1)) ≤ 690 / 2^128 + (h.length : ℝ) / 2^256

attribute [local irreducible] InnerSender.send attempt

theorem complete (kernel : Certified C) :
    Complete kernel.dimensions kernel.certificate.publicSize := by
  intro p x v covers sat r m h run
  let circuit := binary kernel.dimensions x
  let word := p.rsWord v r + scatter m
  let inner := InnerSender.send circuit (p.rsBits v) r.1
  have order := InnerSender.order circuit (p.rsBits v) r.1
  have bound : risk inner (fun _ => 0) ≤ 31 * unitLoss := by
    simpa only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_ofNat] using order.loss
  have correct := Attempt.correct kernel p x v (p.of_cover kernel x v covers sat) r m inner
    (InnerSender.honest circuit (p.rsBits v) r.1)
  constructor
  · refine le_trans ?_ ((totalLoss p.layout circuit word inner (plain Third.shape)
      (Sender.plainBound _) le_rfl order.unique x h).trans ?_)
    · apply expect_le_expect
      intro d _
      apply le_of_eq
      apply Algo.expect_bind_of_replay (attempt p.layout circuit word inner x d).run
      rintro _ (_|z) _
      · rfl
      · simp [penalty,plain]
        rfl
    · unfold unitLoss at *
      linarith only [bound]
  · refine le_trans ?_ ((totalLoss p.layout circuit word inner Sender.solve
      Sender.solveBound (by positivity) order.unique x h).trans ?_)
    · apply expect_le_expect
      intro d _
      exact Honest.replayLoss (attempt p.layout circuit word inner x d)
        (fun z => verify (key kernel.dimensions) p.layout (x,z.1) z.2) h
        (replay _ _ _ _ _ correct d)
    · unfold unitLoss at *
      linarith only [bound]

end Review.Protocol.Recovery
