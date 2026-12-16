import Checks
import Boundary.EndToEnd
import Boundary.Exhaustion
import Boundary.PrivacyPlacement

/-! Pin the claim to the streaming byte verifier, the actual counted pass,
and the concrete schedule. No averaging over a setup distribution. -/
open Ironwood Ironwood.Security Ironwood.Boundary Ironwood.Outer
open scoped Classical

-- Match the reviewed module list to the compiled closure, including private imports.
run_cmd do
  let expected ← IO.FS.lines "rs-knowledge-modules.txt"
  let actual := (← Lean.getEnv).header.moduleNames.filterMap fun n =>
    if (`Ironwood).isPrefixOf n || (`Boundary).isPrefixOf n || (`Privacy).isPrefixOf n
      then some n.toString else none
  for name in actual do
    unless expected.contains name do
      throwError "Unexpected verification module {name}"
  for name in expected do
    unless actual.contains name do
      throwError "Missing verification module {name}"

example {C : R1CS.ChipCircuit} (kernel : Certified C) (p : Placement.Checked)
    (seed : Digest) :
    ∀ q, Knowledge
      (Simulator.Flow.Pipe.verifier (fun _ => p.layout) (fun _ => seed) kernel.dimensions)
      RSM2.unused q
      (fun u x π l => (Inventory.run kernel.dimensions kernel.certificate
        p.layout.privateAt (fun _ => seed) u x π l).1) := by
  intro q a cap
  have h := (RSM2.end_to_end kernel p seed).knowledge q a cap
  unfold RSM2.failureProbability RSM2.recovered RSM2.extract at h
  rw [RSM2.verifier_eq, RSM2.extractor_eq] at h
  simp only [extracts_iff, RecoveryJoinSplit.opens, knowledgeError, verifierCalls]
  exact h

example : [RS.initial, RS.middle, Third.schedule].map (fun s =>
    (s.logN,s.shape.m,s.shape.depth,s.queries,s.shape.anchors,s.shape.workBits,
      (List.range s.shape.depth).reverse.map s.shape.fresh,s.cutoff+1,s.width)) =
    [(20,16,4,56,2,12,[4,4,4,4],268407,197),
     (18,12,4,38,2,12,[4,4,4,4],33643,64),
     (17,7,5,11,27,15,[3,3,3,3,5],134,4)] := by rfl

example : Ironwood.Outer.queryBits = 18 ∧ Verifier.Recovery.tailStart = 2004 ∧ rsMaxBytes = 83564 ∧
    (Privacy.Mask.schedule.map Prod.snd).sum + 128 = 3597 := by decide +kernel

run_cmd auditAxioms [
  ``RSM2.verifier_eq, ``RSM2.extractor_eq,
  ``RSM2.end_to_end, ``RSM2.counted, ``Placement.Checked.bounds,
  ``Placement.Checked.rsStatement, ``Placement.Checked.rsPlaced,
  ``Placement.Checked.rsSeparated, ``Placement.Checked.rsMasked, ``Placement.Checked.rsInstall,
  ``Counters.stages_bound, ``input_unique, ``opens_encoded, ``RS.Additive.injective, ``RS.Code.correct]

#print Ironwood.Boundary.RSM2.Guarantee
#check Ironwood.Boundary.RSM2.end_to_end

namespace Ironwood.Verifier.Recovery

-- Isolate fixed-width decoding and scheduling. These callbacks only check
-- the order of calls and test bytes. They perform no cryptography.
private def trial (tag : UInt8 := 0) (u alpha : Word := 1) : Engine Nat where
  enter _ root answers := do
    guard (root = (6,7) ∧ answers 0 = 8 ∧ answers 1 = 9)
    return 1
  inner s ciphertext nonces := do
    guard (s = 1 ∧ ciphertext 0 = 513 ∧ ciphertext 113 = 10 ∧ nonces 0 = 11 ∧ nonces 30 = 12)
    return 2
  respond s := do
    guard (s = 2)
    return (u,3)
  mix s x y := do
    guard (s = 3 ∧ x = 4 ∧ y = 5)
    return (2,3,4)
  weights s := (fun _ => 37, s+1)
  mask s mu nonce := do
    guard (s = 5 ∧ mu = 13 ∧ nonce = 0x0f0e)
    return (tag,alpha,6)
  finish s _ := do
    guard (s = 6)
    return (24,7)

run_cmd do
  let statement := 1 :: List.replicate 25 (0 : UInt64)
  let mut bytes := "RSM2".toUTF8 ++ ByteArray.mk (Array.replicate 2024 0)
  let marks : List (Nat × UInt8) := [(4,1),(5,2),(1812,10),(1828,11),(1888,12),
    (1890,4),(1906,5),(1922,6),(1938,7),(1954,8),(1970,9),(1986,13),(2002,14),(2003,15)]
  for (i,v) in marks do bytes := bytes.set! i v
  let e := trial 0 1 1
  unless (verify e statement bytes).isSome do throwError "RSM2 prefix test failed"
  for bad in [trial 1 1 1,trial 0 0 1,trial 0 1 0] do
    if (verify bad statement bytes).isSome then throwError "Invalid bridge draw accepted"
  for bad in [bytes.set! 0 0, bytes.extract 0 2000, bytes.push 0,
      bytes ++ ByteArray.mk (Array.replicate 32 0)] do
    if (verify e statement bad).isSome then throwError "Invalid framing accepted"
  for bad in [statement.tail,statement.set 0 2] do
    if (verify e bad bytes).isSome then throwError "Invalid public input accepted"

end Ironwood.Verifier.Recovery
