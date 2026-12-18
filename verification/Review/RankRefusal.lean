import Review.RankMass
import Review.RankObserver

/-! If the proof is hidden, the observer can run first. Its answers
may then affect release, but only through a bounded prior log. -/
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

private theorem exchange (g : Algo Online.Oracle Bool)
    (q : Algo Online.Oracle (Option Reference.Proof)) :
    (q.expect [] fun l out => ((release out).elim (.done false) fun _ => g).expect l (fun _ b => if b then 1 else 0)) =
      (g.expect [] fun l b => if b then
        q.expect l (fun _ out => if (release out).isSome then 1 else 0) else 0) := by
  let f := fun (b : Bool) out => Algo.done (O := Online.Oracle) (b && (release out).isSome)
  have swap := exchangeQueries q [] g f (fun b => if b then 1 else 0)
  simp only [Algo.expect_bind,f,Algo.expect] at swap
  have zero {A : Type} (p : Algo Online.Oracle A) (l : Online.Log) : p.expect l (fun _ _ => 0) = 0 := by
    induction p generalizing l with
    | done => rfl
    | query i next ih =>
      rw [Algo.expect]
      split
      · apply ih
      · simp only [ih,Fintype.expect_const]
  refine Eq.trans ?_ (swap.symm.trans ?_)
  · apply congrArg
    funext l out
    cases release out <;> simp [Algo.expect,zero]
  · apply congrArg
    funext l b
    cases b <;> simp [zero]

theorem erasedView (after : Follow) :
    observation x p (only (erased after)) dims w =
      𝔼 id, (after id none).expect [] fun l b => if b then chance x p id l dims w else 0 := by
  unfold observation RecoveryObserver.view
  rw [Algo.expect,reorderThree]
  apply expect_congr rfl
  intro id _
  rw [expect_comm]
  simp only [only,erased,exchange,OuterProof.commute]
  apply congrArg
  funext l b
  cases b <;> simp only [chance,Bool.false_eq_true,ite_false,Fintype.expect_const,ite_true]

private theorem compare (g : Algo Online.Oracle Bool) (f : Online.Log → ℝ)
    (b : ℝ) (bound : ∀ l : Online.Log, l.length ≤ 2^63 → |f l - b| ≤ 1925 / 2^128)
    (cap : h.length + Reference.maxCalls g ≤ 2^63) :
    |(g.expect h fun l y => if y then f l else 0) - b * yes h g| ≤ 1925 / 2^128 := by
  unfold yes
  induction g generalizing h with
  | done y =>
    cases y
    · norm_num [Algo.expect]
    · simpa only [Algo.expect,ite_true,mul_one] using bound h (by simpa [Reference.maxCalls] using cap)
  | query k next ih =>
    have step (i : Online.Oracle k) (l : Online.Log) (len : l.length ≤ h.length + 1) :
        l.length + Reference.maxCalls (next i) ≤ 2^63 := by
      rw [Reference.maxCalls] at cap
      have := le_sup (f := fun i => Reference.maxCalls (next i)) (mem_univ i)
      omega
    simp only [Algo.expect]
    split
    · apply ih; apply step; omega
    · rw [mul_expect]
      apply uniform
      intro i
      exact ih i _ (step _ _ (by simp))

variable (kernel : Certified C) (covers : Placement.covers p.data C)
    (sat : C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor kernel.certificate.publicSize x) w)

include covers sat in
theorem erasedBound (after : Follow) (parent : Privacy.Trees.Parent)
    (cap : ∀ id, Reference.maxCalls (after id none) ≤ 2^63) :
    |observation x p (only (erased after)) kernel.dimensions w -
      𝔼 id, mass x p id kernel.dimensions parent * yes [] (after id none)| ≤ 1925 / 2^128 := by
  rw [erasedView]
  apply uniform
  intro id
  exact compare [] _ _ _ (fun l => matchMass x p id l w kernel covers sat parent) (by simpa using cap id)

end Review.Prefix.Rank
