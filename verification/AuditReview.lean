import Lean
import Review.Proof.Circuit
import Review.Protocol.Audit

open Lean
open scoped Classical
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 0

example (A : Type) : Subsingleton (Fintype A) := inferInstance
example (A : Type) : Subsingleton (DecidableEq A) := inferInstance

-- With no gates, a single copy [0, 1] must still enforce equality.
example (w : Fin 2 → Bool) :
    let k : Review.R1CS 0 := {
      witnessBits := 2, publicFits := by decide
      constraints := 0, copies := 1
      a := Fin.elim0, b := Fin.elim0, c := Fin.elim0
      copy := fun _ => [0, 1]
    }
    k.Satisfies Fin.elim0 w ↔ w 0 = w 1 := by
  simp [Review.R1CS.Satisfies, List.foldr]

run_cmd auditAxioms [``Review.IronwoodJoinSplit.satisfies_iff, ``Review.recovery_faithful,
  ``Review.solves_iff_satisfies, ``Review.Protocol.Recovery.loadSession_reads_circuit,
  ``Review.decode_from_words, ``Review.circuit_sound, ``Review.circuit_complete,
  ``Review.circuit_iff, ``Review.toR1CS_iff, ``Review.satisfies_iff,
  ``Review.Protocol.Recovery.loadSession, ``Review.Protocol.Recovery.load]

-- Check the executable path separately from the mathematical definitions.
run_cmd do
  let env ← getEnv
  for (name, required) in [
      (``Review.readCircuit, [``checkedDimensions, ``Review.toR1CS]),
      (``Review.recovery_faithful, [``Review.readCircuit, ``Review.checkedCircuit]),
      (``Review.Protocol.Recovery.loadSession, [``checkedDimensions, ``Review.recoveryFile, ``Review.checkedCircuit]),
      (``Review.Protocol.Recovery.Session.witnessKnowledge, [``Review.solves_iff_satisfies]),
      (``Review.Protocol.Recovery.Session.honestAcceptance, [``Review.satisfies_iff]),
      (``checkedDimensions, [``checkedRecovery]),
      (``checkedRecovery, [``Ironwood.R1CS.Circuit.JoinSplit.compiledRecovery,
        ``Ironwood.Recovery.certify, ``matchesArtifact, ``Ironwood.R1CS.Circuit.Export.encodeKernel])] do
    let some decl := env.find? name | throwError "Missing {name}"
    for dependency in required do
      unless decl.getUsedConstantsAsSet.contains dependency do
        throwError "{name} lost {dependency}"

-- Follow the meaning of the public postcondition. Proof terms have
-- already been checked by Lean. Inspect the compiled expressions so
-- implicit arguments, inferred instances and reference aliases count.
def traceReview (file : String) (root : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let some decl := env.find? root | throwError "Missing {root}"
  let signatureOnly := [``Review.Protocol.Recovery.load, ``Review.Protocol.Recovery.loadSession].contains root
  let contract := decl.isTheorem || signatureOnly
  if contract then
    let sig ← Elab.Command.liftTermElabM <| withOptions (fun opts =>
        if root == ``Review.Protocol.Recovery.loadSession then
          (opts.setBool `pp.funBinderTypes true).setBool `pp.proofs true
        else if signatureOnly then opts.setBool `pp.funBinderTypes true else opts) do
      let fmt ← PrettyPrinter.ppSignature root
      pure (fmt.fmt.pretty 100)
    IO.FS.writeFile s!"../target/{file}-statement.txt" (sig ++ "\n")
  let mut pending := if contract then
    decl.type.getUsedConstantsAsSet.toList.toArray else #[root]
  -- A constructor and its inductive type form a cycle in Lean. Read them
  -- as one declaration, keeping dependencies from every constructor.
  let owner := fun n => match env.find? n with
    | some (.ctorInfo c) => c.induct.toString
    | _ => n.toString
  let mut graph := #[(root.toString, pending.map owner)]
  let mut seen : NameSet := {}
  let mut spans := #[]
  let mut signatures := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some idx := env.getModuleIdxFor? n | throwError "No module for {n}"
    let mod := env.header.moduleNames[idx.toNat]!
    if [`Init,`Lean,`Std,`Mathlib,`Batteries,`Qq,`Aesop].any (·.isPrefixOf mod) then continue
    let some c := env.find? n | throwError "No definition for {n}"
    if c.isTheorem then continue
    -- This claim holds for whatever matrices the reader returns. The
    -- session must provably return those matrices and respect Satisfies.
    -- Audit the reader's implementation and the two linking proofs above.
    if root == ``Review.recovery_faithful && n == ``Review.readCircuit then
      for d in c.type.getUsedConstantsAsSet do pending := pending.push d
      continue
    if root == ``Review.Protocol.Recovery.loadSession &&
        [`Review.Protocol.Simulation, `Review.Simulation, `Review.Rank].any (·.isPrefixOf mod) then
      throwError "The contract depends on proof machinery {n} in {mod}"
    -- A finite enumeration and a decision procedure for equality are
    -- unique up to equality. Their implementations cannot affect the game.
    let target := c.type.getForallBody
    let unique := target.isAppOf ``Fintype || target.isAppOf ``DecidableEq
    let deps := if unique then c.type.getUsedConstantsAsSet else c.getUsedConstantsAsSet
    for d in deps do pending := pending.push d
    if [``Review.IronwoodJoinSplit.Satisfies, ``Review.recovery_faithful, ``Review.Protocol.Recovery.loadSession].contains root then
      graph := graph.push (owner n, deps.toList.toArray.map owner)
    if unique then continue
    if let .opaqueInfo _ := c then throwError "Opaque dependency {n}"
    let pos ← findDeclarationRanges? n
    let a := pos.map (fun p => p.range.pos.line) |>.getD 0
    let b := pos.map (fun p => p.range.endPos.line) |>.getD 0
    -- Auxiliary recursors share the source span of their inductive type.
    -- Follow their dependencies above, but display the type's own signature.
    if a > 0 && (c.isDefinition || c.isInductive) && !env.isProjectionFn n && !isAuxRecursor env n then
      let sig ← Elab.Command.liftTermElabM do
        let fmt ← PrettyPrinter.ppSignature n
        pure (fmt.fmt.pretty 100)
      -- Structural recursion puts the recursive clauses into a local _f.
      -- Include its calls in the reading links for the enclosing definition.
      let mut calls := c.getUsedConstantsAsSet
      let helper := n ++ `_f
      if calls.contains helper then
        if let some f := env.find? helper then
          for d in f.getUsedConstantsAsSet do calls := calls.insert d
      let uses := calls.toList.map fun d => (privateToUserName d).toString
      signatures := signatures.push (Json.mkObj [
        ("module", toJson mod.toString), ("line", toJson a), ("id", toJson n.toString),
        ("name", toJson (privateToUserName n).toString), ("signature", toJson sig),
        ("uses", toJson (uses.mergeSort (· < ·)))])
    spans := spans.push s!"{mod} {a} {b} {n}"
  if graph.size > 1 then
    IO.FS.writeFile s!"../target/{file}-graph.json" (toJson graph).compress
  if root == ``Review.R1CS.Satisfies then
    for n in [``Review.R1CS.a, ``Review.R1CS.b, ``Review.R1CS.c, ``Review.R1CS.copy] do
      unless seen.contains n do throwError "{root} lost {n}"
  if root == ``Review.recovery_faithful then
    for n in [``Review.RecoveryBridge, ``Review.recoveryFile, ``Review.readCircuit,
        ``Review.CheckedCircuit, ``Review.R1CS.Satisfies, ``Review.publicInput,
        ``Review.IronwoodJoinSplit.AuxiliaryInput, ``Review.IronwoodJoinSplit.Satisfies, ``Ironwood.Security.Opens,
        ``RecoveryJoinSplit.transferRules, ``RecoveryJoinSplit.Sequential.defined] do
      unless seen.contains n do throwError "{root} lost {n}"
  -- Check each guarantee separately. A dependency in another conjunct
  -- must not conceal a weaker game, even when the HTML reader is disabled.
  let required := match root with
    | ``Review.Protocol.Recovery.loadSession =>
      [``Review.Protocol.Recovery.Knowledge, ``Review.Protocol.Recovery.Complete,
       ``Review.Protocol.Recovery.ZeroKnowledge, ``Review.Protocol.Recovery.Session, ``Review.CheckedCircuit,
       ``Review.Protocol.Recovery.Session.HonestAcceptance,
       ``Review.Protocol.Recovery.Session.WitnessKnowledge]
    | ``Review.Protocol.Recovery.Session.HonestAcceptance =>
      [``Review.R1CS.Satisfies, ``Review.publicInput, ``Review.Protocol.Recovery.sender,
       ``Review.Protocol.Recovery.verify]
    | ``Review.Protocol.Recovery.Session.WitnessKnowledge =>
      [``Review.R1CS.Satisfies, ``Review.publicInput, ``Review.Protocol.Recovery.recovered,
       ``Review.Protocol.Recovery.verify, ``Review.FailureBound, ``Ironwood.Security.Opens,
       ``Review.IronwoodJoinSplit.Satisfies, ``Review.CheckedCircuit.decode]
    | ``Review.Protocol.Recovery.load =>
      [``Review.Protocol.Recovery.Knowledge, ``Review.Protocol.Recovery.verify, ``Review.check,
       ``Review.Cost, ``Review.FailureBound, ``Ironwood.Security.Opens]
    | ``Review.Protocol.Recovery.Complete =>
      [``Review.Protocol.Recovery.sender, ``Review.Attempt.send, ``Review.Protocol.Recovery.verify,
       ``Ironwood.Boundary.Placement.covers, ``Ironwood.R1CS.ChipCircuit.Satisfies]
    | ``Review.Protocol.Recovery.ZeroKnowledge =>
      [``Review.Protocol.Recovery.realView, ``Review.Protocol.Recovery.sender, ``Review.Attempt.send,
       ``Review.Prefix.Rank.Sampler.run, ``Review.Prefix.Rank.Preserves, ``Review.Prefix.yes,
       ``Ironwood.Boundary.Reference.maxCalls, ``Ironwood.Boundary.Placement.covers,
       ``Ironwood.R1CS.ChipCircuit.Satisfies]
    | ``Review.Protocol.Recovery.observerBound =>
      [``Review.Protocol.Recovery.realView, ``Review.Protocol.Recovery.releasedView, ``Review.Protocol.Recovery.sender]
    | ``Review.Protocol.Transcript.adaptive =>
      [``Review.Protocol.Transcript.real, ``Review.Protocol.Transcript.simulate, ``Review.Protocol.Transcript.watch]
    | _ => []
  unless required.isEmpty do
    -- The verifier adjusts link weights without encoding a witness.
    let shear := if root == ``Review.Protocol.Recovery.load then
      ``Ironwood.Outer.Shear.correction else ``Ironwood.Outer.Shear.code
    for n in required ++ [``Review.Protocol.primaryTaps, ``Review.Protocol.secondaryTaps,
        shear, ``Drift.Algo.expect] do
      unless seen.contains n do throwError "{root} lost {n}"
  IO.FS.writeFile s!"../target/{file}-types.json" (Json.arr signatures).compress
  let data := String.intercalate "\n" (spans.qsort (· < ·)).toList
  IO.FS.writeFile s!"../target/{file}-deps.txt" (data ++ "\n")

run_cmd do
  traceReview "r1cs" ``Review.R1CS.Satisfies
  traceReview "opening" ``Review.IronwoodJoinSplit.Satisfies
  traceReview "bridge" ``Review.CheckedCircuit
  traceReview "circuit" ``Review.recovery_faithful
  traceReview "observer" ``Review.Protocol.Recovery.observerBound
  traceReview "session" ``Review.Protocol.Recovery.loadSession
  -- Trace each conclusion independently, then check the union against loadSession.
  traceReview "r1cs-acceptance" ``Review.Protocol.Recovery.Session.HonestAcceptance
  traceReview "r1cs-extraction" ``Review.Protocol.Recovery.Session.WitnessKnowledge
  traceReview "honest" ``Review.Protocol.Recovery.Complete
  traceReview "zk" ``Review.Protocol.Recovery.ZeroKnowledge
  traceReview "recovery" ``Review.Protocol.Recovery.load
  traceReview "knowledge" ``Review.Protocol.knowledge
  traceReview "complete" ``Review.Protocol.Honest.completeness
  traceReview "publish" ``Review.Protocol.Honest.refusal
  traceReview "privacy" ``Review.Protocol.privacy
  traceReview "shared" ``Review.Protocol.Transcript.adaptive
  traceReview "refusal" ``Review.Protocol.refusal
  traceReview "field" ``Review.Protocol.fieldLoss
