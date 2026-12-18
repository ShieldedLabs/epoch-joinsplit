import Review.RankRate

/-! The mass of the public release procedure is obtained by accepting
every published proof. This probability determines the simulator's
refusal branch for the same identifier. -/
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

variable (kernel : Certified C) (covers : Placement.covers p.data C)
    (sat : C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor kernel.certificate.publicSize x) w)
variable (parent : Privacy.Trees.Parent)

include covers sat in
private theorem approximate {q : ℕ} (prior : Cache h q) :
    |weight x p d h kernel.dimensions w true - mass x p d kernel.dimensions h parent| ≤
      1635 / 2^128 := by
  have same (a : Reference.Proof) : select true d (some a) = only (fun _ _ => .done true) d (some a) := by
    by_cases ok : Guard.Allowed a.stages <;> simp [only,select,release,Option.filter,result,ok]
  unfold weight
  simp only [same]
  exact joint x p (fun _ _ => .done true) w kernel covers sat parent h d prior
    (fun _ => by simp [Reference.maxCalls])

include covers sat in
theorem matchMass {q : ℕ} (prior : Cache h q) (l : Online.Log) (cap : l.length ≤ 2^63) :
    |chance x p d l kernel.dimensions w - mass x p d kernel.dimensions h parent| ≤ 1925 / 2^128 := by
  have yes := weight_le x p d h w kernel covers sat true
  have no := weight_le x p d h w kernel covers sat false
  simp only [portion,ite_true,Bool.false_eq_true,ite_false] at yes no
  have sum := total x p d h kernel.dimensions w
  have closeness := abs_le.mp (approximate x p d h w kernel covers sat parent prior)
  have bound := rate x p d l w kernel covers sat cap
  rw [abs_le]
  constructor <;> linarith only [yes,no,sum,closeness.1,closeness.2,bound.1,bound.2]

end Review.Prefix.Rank
