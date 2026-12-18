import Review.RankRelease
import Review.RootFresh

/-! The chance of releasing a proof stays close to the public rank
pass rate even after queries made with the session identifier in hand. -/
noncomputable section
namespace Review.Prefix.Rank
open DriftLab Ironwood Boundary OuterProof Fields Finset Privacy.RS Composition
open Privacy.RS.Concrete (scatter)
open FiatShamir.Blake3 (Digest)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000
attribute [local irreducible] full Finset.expect Batching.nonces released SearchTape.draw
attribute [local irreducible] Review.prove Attempt.prove InnerSender.send independent
variable (x : Security.Public) (p : Placement.Checked) (d : Digest) (h : Online.Log)
  {C : R1CS.ChipCircuit} (dims : Dimensions C) (w : R1CS.Witness C.numWords)

def chance :=
  𝔼 r, 𝔼 m, (Review.prove dims p x w r m d).run.expect h
    fun _ out => if (release out).isSome then 1 else 0

def weight (pass : Bool) :=
  𝔼 m, 𝔼 r, seen (Review.prove dims p x w r m d) h fun l a =>
    yes l (select pass d (some a))

private theorem fixed (cap : h.length ≤ 2^63) :
    |chance x p d h dims w - weight x p d h dims w true| ≤ 1 / 2^128 := by
  unfold chance weight
  conv_lhs => arg 1; rhs; rw [expect_comm]
  apply uniform
  intro r
  let I := binary dims x
  let word := p.rsWord w r
  let make := InnerSender.send I (p.rsBits w) r.1
  let pay := fun (_ : Online.Log) (out : Option Reference.Proof) =>
    if (release out).isSome then (1:ℝ) else 0
  have eq : (fun l (out : Option Reference.Proof) =>
      out.elim 0 (fun a => yes l (select true d (some a)))) = pay := by
    funext l out
    cases out with
    | none => rfl
    | some a =>
      by_cases ok : Guard.Allowed a.stages <;>
        simp [pay,release,select,result,yes,Algo.expect,ok]
  unfold seen
  rw [eq]
  refine (OuterProof.average _ _ _ ?_).trans (Root.bound h x d word cap)
  intro m
  let u := word + scatter m
  let go := fun (t : FirstTree) => (Attempt.send p.layout I u make t
    (Reference.stamp x ⟨d,t.digest⟩)).run
  have run : (Review.prove dims p x w r m d).run = (firstTree u).bind go := by
    simp only [Review.prove,Attempt.prove,Check.useAlgo,Check.bind,Bind.bind,Algo.bind_assoc,Algo.bind]
    rfl
  rw [run,Algo.expect_bind]
  simp only [firstTree,OuterProof.commit,rawThen]
  apply distance
  intro l tree
  unfold Root.named
  split
  · rename_i fresh
    have ord := (InnerSender.order I (p.rsBits w) r.1).unique
    have same : (go tree).expect l pay = independent (go tree) l pay := by
      apply replaceOnce _ _ _ (Attempt.once p.layout I u make ord tree _)
      intro k used _
      cases e : l.lookup k with
      | none => rfl
      | some y => exact (fresh _ (DriftLab.Log.mem_of_lookup e) used).elim
    exact abs_nonpos_iff.mpr (sub_eq_zero.mpr same)
  · obtain ⟨a,b⟩ := boundedDraws (go tree) l pay (by intro _ _; unfold pay; split <;> simp)
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ b.1).trans a.2,(sub_le_self _ a.1).trans b.2⟩

variable (kernel : Certified C) (covers : Placement.covers p.data C)
    (sat : C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor kernel.certificate.publicSize x) w)

include covers sat in
theorem weight_le (pass : Bool) :
    weight x p d h kernel.dimensions w pass ≤ portion pass := by
  let I := binary kernel.dimensions x
  unfold weight
  simp only [fun m => prepare x d h (fun l proof => yes l (select pass d (some proof))) p w m
    kernel covers sat]
  rw [draw I x d h p w (select pass)]
  have pos : 0 ≤ portion pass := by
    rw [portion_eq]
    apply expect_nonneg
    intro _ _
    split <;> simp
  apply sample_le pos
  exact fun s t => rankLoss _ _ _ _ _ s t h pass

private theorem all (q : Algo Online.Oracle (Option Reference.Proof)) :
    independent q h (fun l out => out.elim 0 (fun a => yes l (select true d (some a)))) +
    independent q h (fun l out => out.elim 0 (fun a => yes l (select false d (some a)))) +
    independent q h refused = 1 := by
  induction q generalizing h with
  | done y =>
    cases y with
    | none => simp [independent,refused]
    | some a =>
      by_cases ok : Guard.Allowed a.stages <;>
        simp [independent,refused,yes,select,result,Algo.expect,ok]
  | query i next ih =>
    simp only [independent]
    split
    · split
      · apply ih
      · simp only [← expect_add_distrib,ih,Fintype.expect_const]
    · simp only [← expect_add_distrib,ih,Fintype.expect_const]

theorem total :
    1 ≤ weight x p d h dims w true + weight x p d h dims w false + 289 / 2^128 := by
  let I := binary dims x
  have low (m : Masks) (r : Privacy.Bridge.Seeds) :
      independent (Review.prove dims p x w r m d).run h refused ≤ 289 / 2^128 := by
    have order := InnerSender.order I (p.rsBits w) r.1
    have loss := order.loss
    norm_num [Sender.unitLoss] at loss
    unfold Review.prove
    refine (Attempt.independentRefusal p.layout I (p.rsWord w r + scatter m)
      (InnerSender.send I (p.rsBits w) r.1) x h d).trans ?_
    exact (add_le_add_left loss _).trans (by norm_num)
  unfold weight seen
  have point (m r) := (all d h (Review.prove dims p x w r m d).run).symm.le.trans
    (add_le_add_right (low m r) _)
  have avg := expect_le_expect (s := univ) fun m _ => expect_le_expect (s := univ) fun r _ => point m r
  simpa only [expect_add_distrib,Fintype.expect_const] using avg

include covers sat in
theorem rate (cap : h.length ≤ 2^63) :
    chance x p d h kernel.dimensions w ∈ Set.Icc
      (1 - Tests.positionLoss - 290 / 2^128) (1 - Tests.positionLoss + 1 / 2^128) := by
  have yes := weight_le x p d h w kernel covers sat true
  have no := weight_le x p d h w kernel covers sat false
  simp only [portion,ite_true,Bool.false_eq_true,ite_false] at yes no
  have diff := abs_le.mp (fixed x p d h kernel.dimensions w cap)
  have sum := total x p d h kernel.dimensions w
  constructor <;> linarith only [yes,no,diff.1,diff.2,sum]

end Review.Prefix.Rank
