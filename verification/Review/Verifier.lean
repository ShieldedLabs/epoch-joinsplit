import Review.Inner
import Review.Knowledge
import Boundary.Reference

/-! Fixed data are the three binary forms per gate and the copy forms.
An entry lists the bit addresses XORed together. The layout can be
chosen arbitrarily before the prover runs. The prover cannot supply it. -/
noncomputable section
namespace Review
open Ironwood Boundary Reference Composition Online Security Drift
open scoped Classical
set_option maxRecDepth 6000
set_option synthInstance.maxSize 5000

/-- Coefficients of the affine equation e(t) = 0, by evaluation at zero
and each unit vector. Over the binary field, plus and minus coincide. -/
def affine (e : Word → F) : Composition.Claim :=
  -- Changing one slot from zero to one isolates its coefficient in e.
  ⟨0,fun i j => e (fun a b => if a = i ∧ b = j then 1 else 0) - e 0,e 0⟩

/-- Restore the 13 public words from their bits. A missing private
address reads as zero. -/
def words (L : Layout) (x : Public) (t : Word) : Packed := fun i =>
  -- The first 13 words hold the leading one and the public statement.
  if i.val < 13 then ∑ j, Inner.monbijouBasis j * Drift.Binary.bit (publicBits x (finProdFinEquiv (i,j)))
  else (L.privateAt i).elim 0 (get t)

/-- Evaluate the terminal inner equation on the proposed table, then
combine the helper, response and mask checks. -/
def equation (L : Layout) (x : Public) (z : Result) (b : Batch) (alpha : F) (t : Word) :=
  -- t is a hypothetical table. The verifier only needs the coefficients of this equation.
  let p := L.readPads t
  let v := b.response
  -- In this field a + b = 0 means a = b. Compare the weighted words with their target.
  let inner := pairing z.plan.coeff (words L x t) + z.target p
  -- The helper ties the three reserved slots c, r and s to the pad p.b.
  let helper := get t L.c + (get t L.r)^2 + get t L.s * p.b
  let root := Inner.rootTerms 7 (Inner.Switch.weights 7 z.plan.coins.rho).2 p.frob
  -- dx and dy measure the errors in the two answers to the challenge u.
  let dx := v.x + root + v.u * get t L.r
  let dy := v.y + z.scale * p.a + v.u^2 * get t L.s
  -- Compare the claimed sum mu with the weighted entries of t.
  let mask := (∑ i, ∑ j, b.weights i j * t i j) + b.mu
  -- Expanding cancels the nonlinear terms. What remains is one affine equation.
  inner + v.u^2 * helper + dx^2 + p.b * dy + b.a * dx + b.d * dy + alpha * mask

open Outer in
def check (k : Key) (layout : Layout) (x : Public) (p : Proof)
    (enc₁ : Binary.Cube First.shape.m F → First.schedule.Position → F := fun t i => encode t i.val)
    (enc₂ : Binary.Cube Second.shape.m F → Second.schedule.Position → F := fun t i => encode t i.val) :
    Check Online.Oracle Exits := do
  -- Bind the first commitment to the submitted bytes x before asking for points.
  let a := stamp x p.first
  let points ← atKey (.first a) (Check.ask (O := Online.Reply (.first a)) .entry)
  -- Pair the sampled points with the values claimed in the proof.
  let pin : EntryPin := ⟨points,p.stages.entryValues⟩
  -- The inner check and the bridge use the same pin in separate oracle keys.
  let z ← atKey (.inner a pin) (inner k p.inner)
  let (batch,alpha) ← atKey (.bridge a pin) (bridge z.plan p.bridge)
  -- Turn the combined equation into the starting claim for the three folding stages.
  let claim := affine (equation layout x z batch.val alpha)
  verifyStages a (stamp x p.second) (stamp x p.third) points claim p.stages enc₁ enc₂

def verify (k : Key) (layout : Layout) : Verifier Online.Oracle Proof := fun x p => (check k layout x p).run

def Secure (k : Key) := ∀ layout, Knowledge Online.raw (verify k layout)

end Review
