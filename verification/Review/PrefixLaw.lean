import Review.BridgeLaw

/-! Joint law of the inner and bridge searches in the independent
challenge experiment. The continuation sees both complete histories.
A failed search contributes zero, with no conditioning on release. -/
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

abbrev Score := InnerCheck.History → InnerProof → Batching.History → Batching.Result → ℝ

variable (I : Circuit) (p : Placement.Checked) {n : ℕ} (w : R1CS.Witness n) (m : Masks)

def real (r : Seeds) (pay : Score) :=
  released (InnerSender.send I (p.rsBits w) r.1) fun l v =>
    let opening := p.layout.opening I (p.rsWord w r + scatter m)
    released (Batching.send Batching.nonces opening v.2) (pay l v.1)

/-- The public inputs are the circuit and the mask. The ciphertext and
two responses are fresh independent samples. -/
def simulate (pay : Score) :=
  𝔼 y : Seeds, released (InnerSender.simulate I y.1) fun l v =>
    released (Batching.simulate m Batching.nonces (v.2.plan I y.1) y.2) (pay l v.1)

/-- Preserve the inverse change of variables for the outer continuation,
which still commits to the private word. -/
def inverse (bits : InnerSender.Bits) (y : Seeds) (t : InnerTape) (r : Batching.Result) :=
  read (t.clear I bits) (t.plan I) r.batch.response.u y

def coupled (bits : InnerSender.Bits) (pay : Seeds → Score) :=
  𝔼 y : Seeds, released (InnerSender.simulate I y.1) fun l v =>
    released (Batching.simulate m Batching.nonces (v.2.plan I y.1) y.2)
      fun h r => pay (inverse I bits y v.2 r) l v.1 h r

variable {C : R1CS.ChipCircuit} (kernel : Certified C) (x : Security.Public)
  (wit : R1CS.Witness C.numWords) (covers : Placement.covers p.data C)
  (sat : C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor kernel.certificate.publicSize x) wit)

include covers sat in
theorem exchange (pay : Seeds → Score) :
    let J := binary kernel.dimensions x
    (𝔼 r, real J p wit m r (pay r)) = coupled J m (p.rsBits wit) pay := by
  intro J
  unfold real coupled
  rw [← univ_product_univ,expect_product,← univ_product_univ,expect_product,univ_product_univ]
  simp only [InnerSender.releaseMean]
  rw [InnerSender.exchangePad]
  apply expect_congr rfl
  intro c _
  apply InnerSender.releaseEq
  rintro l ⟨msg,t⟩
  have placed := p.rsMasked (p.rsPlaced kernel x wit covers sat t) (fun _ => m)
  exact Batching.exchange p wit m ((t.clear J (p.rsBits wit)).unmask c) (t.plan J c) J placed
    Batching.nonces (fun rs => pay ((t.clear J (p.rsBits wit)).unmask c,rs) l msg)

include covers sat in
theorem privacy (pay : Score) :
    let J := binary kernel.dimensions x
    (𝔼 r, real J p wit m r pay) = simulate J m pay :=
  exchange p m kernel x wit covers sat (fun _ => pay)

end Review.Prefix
