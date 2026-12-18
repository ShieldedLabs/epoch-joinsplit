import Review.Protocol.RecoveryView
import Review.Simulation.PrefixTape
import Review.Observation

/-! Sample the inner ciphertext, bridge responses and search histories
without the witness. Only the word passed to the outer continuation
still depends on it. Keep the public basis and the prior oracle history. -/
noncomputable section
namespace Review.Protocol.Recovery
open Drift Ironwood Boundary Composition Fields Finset Privacy.RS
open Privacy.RS.Concrete (scatter)
open FiatShamir.Blake3 (Digest)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 900000
attribute [local irreducible] Finset.expect finish InnerSender.send Batching.send Batching.nonces

variable (x : Security.Public) (d : Digest) (h : Online.Log)
    (I : Circuit) (L : Layout) (after : Option Message → Algo Online.Oracle Bool)

def continuation (word : Word) :=
  Prefix.outerWith x d h word (Honest.firstTree word d) (finish L I word)
    (fun log receipt => Prefix.yes log (after (some receipt.1)))

variable {C : R1CS.ChipCircuit} (p : Placement.Checked) (w : R1CS.Witness C.numWords)
    (kernel : Certified C) (sat : p.Satisfies C.toInstance kernel.certificate.publicSize x w)

include sat in
private theorem exchange (m : Masks) :
    let J := binary kernel.dimensions x
    (𝔼 r, seen (sender kernel.dimensions p x w r m d) h fun l z =>
      Prefix.yes l (after (some z))) =
    Prefix.coupled J m (p.rsBits w) fun r =>
      continuation x d h J p.layout after (p.rsWord w r + scatter m) := by
  intro J
  refine Eq.trans ?_ (Prefix.exchange p m kernel x w sat
    (fun r => continuation x d h J p.layout after (p.rsWord w r + scatter m)))
  apply expect_congr rfl
  intro r _
  let word := p.rsWord w r + scatter m
  unfold sender prove
  simp only [seen_bind,seen_pure]
  exact Prefix.rearrangeWith x d h J p.layout word (InnerSender.send J (p.rsBits w) r.1)
    (finish p.layout J word) (fun log receipt => Prefix.yes log (after (some receipt.1))) _

variable (dims : Dimensions C) {A : Type} (start : Algo Online.Oracle A) (placement : A → Placement.Checked)
    (input : A → Security.Public) (witness : A → R1CS.Witness C.numWords)
    (observe : A → Digest → Option Message → Algo Online.Oracle Bool)

/-- Draw the public path first. The bridge history uses the same weighted
sum as the outer equation. A failed search contributes zero. -/
def prefixView :=
  start.expect [] fun h a =>
    let J := binary dims (input a)
    let p := placement a
    𝔼 d, Prefix.paths J fun s v α t => 𝔼 m,
      let word := s.word J p (witness a) + scatter m
      s.resume J v α t (Outer.Equation.dot (scatter v) word)
        (continuation (input a) d h J p.layout (observe a d) word)

variable (valid : ∀ a, (placement a).Satisfies C.toInstance kernel.certificate.publicSize
  (input a) (witness a))

include valid in
theorem prefixLaw :
    releasedView kernel.dimensions start placement input witness observe =
      prefixView kernel.dimensions start placement input witness observe := by
  unfold releasedView prefixView
  apply congrArg
  funext h a
  rw [Prefix.reorderThree]
  apply expect_congr rfl
  intro id _
  let J := binary kernel.dimensions (input a)
  let p := placement a
  refine Eq.trans ?_ (Prefix.maskLast J p (witness a)
    (continuation (input a) id h J p.layout (observe a id)))
  apply expect_congr rfl
  intro m _
  exact exchange (input a) id h (observe a id) p (witness a) kernel (valid a) m

include valid in
theorem prefixBound :
    |realView kernel.dimensions start placement input witness observe -
      prefixView kernel.dimensions start placement input witness observe| ≤
      466 / 2^128 + (Reference.maxCalls start : ℝ) / 2^256 := by
  rw [← prefixLaw kernel start placement input witness observe valid]
  exact observerBound _ _ _ _ _ _

end Review.Protocol.Recovery
