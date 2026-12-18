import Lean
import Review.System
import Review.Outer.Fresh
import Review.RSM4.Audit

open Lean
open scoped Classical
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 0

example (A : Type) : Subsingleton (Fintype A) := inferInstance
example (A : Type) : Subsingleton (DecidableEq A) := inferInstance
noncomputable example : IO {sys : Review.System Ironwood.Online.Oracle Ironwood.Boundary.Reference.Proof //
    sys.Secure Ironwood.Online.raw} := Review.loadSystem
noncomputable example : IO {sys : Review.System Ironwood.Online.Oracle Ironwood.Boundary.Reference.Proof //
    sys.Secure Ironwood.Online.raw ∧
    sys.verify = Review.verify sys.key} := Review.loadVerifier

noncomputable example : IO {i : Review.Instance //
    (∀ layout, Review.Knowledge Ironwood.Online.raw (Review.verify (Review.key i.dims) layout)) ∧
    Ironwood.Boundary.Private i.dims i.width} := Review.load

noncomputable example : IO {i : Review.Instance // Review.Guarantees i ∧
    Review.Fields.Guard.Joint i.dims i.width ∧ Review.Fields.Complete i.dims i.width ∧
    ∀ parent, Review.Fields.Joint parent i.dims i.width} := Review.loadWithOuter

run_cmd auditAxioms [``Review.loadSystem, ``Review.loadVerifier, ``Review.System.Secure.honest,
  ``Review.recovery_secure, ``Review.recovery_failure,
  ``Review.recovery_real, ``Review.recovery_packed, ``Review.opening_satisfies, ``Review.satisfies_iff, ``Review.retained_iff,
  ``Ironwood.Boundary.Placement.ofCheck_data,
  ``Review.Prefix.Rank.simulate_eq, ``Review.Prefix.Rank.Sampled.publication,
  ``Review.Prefix.Rank.Sampler.total, ``Review.loadSession, ``Review.Prefix.Rank.guarantees,
  ``Review.Prefix.Rank.adaptiveInputs, ``Review.Prefix.Rank.fromCache, ``Review.Prefix.priorCharge,
  ``Review.Prefix.Rank.normalized, ``Review.Prefix.Rank.releasedAt, ``Review.Prefix.Rank.joint,
  ``Review.Prefix.Rank.replaceAt, ``Review.Forest.outerFrom, ``Review.Raw.unsafeBound, ``Review.Raw.Slots.hide,
  ``Review.Prefix.Rank.adaptive, ``Review.Prefix.Rank.probability, ``Review.Prefix.Rank.privacy,
  ``Review.Prefix.Rank.erasedBound, ``Review.Prefix.Rank.matchMass, ``Review.Prefix.Rank.rate,
  ``Review.Root.bound, ``Review.Root.guessed, ``Review.Root.entropy,
  ``Review.Prefix.Rank.indistinguishable, ``Review.Prefix.Rank.releasedPrivacy,
  ``Review.Prefix.Rank.acceptance, ``Review.Prefix.Rank.rankLoss,
  ``Review.loadAttempt, ``Review.Prefix.recoveryPrivacy,
  ``Review.Prefix.releaseBound, ``Review.Prefix.refusal, ``Review.Prefix.sampleBound,
  ``Review.Prefix.pathBound, ``Review.Prefix.draw, ``Review.Prefix.pathPrivacy,
  ``Review.Prefix.disclose, ``Review.Prefix.recorded, ``Review.Prefix.resume, ``Review.Prefix.score,
  ``Review.Fields.tapeScore, ``Review.Fields.SplitLog.record, ``Review.Prefix.maskLast,
  ``Review.Prefix.compiled, ``Review.Prefix.valid, ``Review.Batching.factor,
  ``Review.Prefix.exactView, ``Review.Prefix.compare,
  ``Review.Prefix.prepare, ``Review.Prefix.exchange, ``Review.Prefix.privacy, ``Review.Fields.cached,
  ``Review.Batching.exchange, ``Review.Batching.weighted, ``Review.InnerSender.exchangePad,
  ``Review.InnerSender.privacy, ``Review.InnerSender.slice,
  ``Review.loadRecovery, ``Review.complete, ``Review.Attempt.certified,
  ``Review.InnerSender.honest, ``Review.InnerSender.order, ``Review.InnerSender.replay,
  ``Review.InnerSender.Runs.loss, ``Review.Attempt.challenges, ``Review.Attempt.replay,
  ``Review.Batching.replay, ``Review.Batching.bound, ``Review.RecoveryObserver.replace,
  ``Review.loadGuarded, ``Review.loadWithOuter, ``Review.load, ``Review.bundle, ``Ironwood.Boundary.privacy,
  ``Ironwood.Privacy.RS.Concrete.PublicTape.firstClaim,
  ``Review.OuterProof.exchangeQueries, ``Review.Fields.Guard.adaptive,
  ``Review.Fields.Guard.joint, ``Review.Fields.Guard.privacy, ``Review.Fields.Guard.availability,
  ``Review.Fields.Guard.allowed_iff, ``Review.OuterProof.hiddenQueries,
  ``Review.Fields.Tests.rank_iff, ``Review.Fields.Tests.eligible_iff,
  ``Review.Fields.Tests.Sampling.bound, ``Review.Fields.Tests.Columns.first,
  ``Review.Fields.Tests.Columns.second, ``Review.Fields.Tests.positionLoss_le,
  ``Review.Fields.Tests.testLoss_le, ``Review.Fields.Tests.regular, ``Review.Fields.Tests.points,
  ``Review.Fields.jointComplete, ``Review.Fields.jointPrivacy, ``Review.Fields.solves, ``Review.Fields.independentLoss,
  ``Review.Fields.attemptPrivacy, ``Review.Fields.fieldPrivacy, ``Review.Fields.randomPrivacy,
  ``Review.Fields.fixObserver, ``Review.Fields.watchMixed,
  ``Review.Fields.recoveryDrawBound, ``Review.Fields.publicEquation,
  ``Review.Fields.publicLaw, ``Review.Fields.recoveryFieldBound, ``Review.Fields.Post.budget, ``Review.Fields.beforeClaim,
  ``Review.Fields.resumeLog_split, ``Review.Fields.watch_split,
  ``Review.Fields.Post.law, ``Review.Fields.viewLaw, ``Review.Fields.cacheLaw,
  ``Review.Fields.recoveryTapeBound, ``Review.Fields.tapeLaw, ``Review.Fields.recover,
  ``Review.Fields.proverLaw, ``Review.Fields.afterLaw, ``Review.Fields.lastAgree,
  ``Review.Fields.stable, ``Review.Fields.weightsAtExit, ``Review.Fields.leftLink,
  ``Review.Fields.rightLink, ``Review.Fields.Follows.agree,
  ``Review.Fields.nextDraws, ``Review.Fields.terminalDraws,
  ``Review.Fields.firstDraws, ``Review.Fields.schedule, ``Review.Fields.regroup_average,
  ``Review.Fields.PointDraw.allDraws, ``Review.Fields.PointDraw.blocks,
  ``Review.Fields.structured, ``Review.Fields.stage, ``Review.Fields.work_congr,
  ``Review.Fields.SearchTape.factor, ``Review.Fields.SearchTape.congr,
  ``Review.Fields.agreement, ``Review.Fields.reconstruct, ``Review.Fields.Aligned.carry,
  ``Review.Fields.folds, ``Review.Fields.enter, ``Review.Fields.follow, ``Review.Fields.finish,
  ``Review.Forest.commitments,
  ``Review.Forest.outerPrivacy, ``Review.Forest.between, ``Review.Forest.coupled, ``Review.Forest.realCommit,
  ``Review.Raw.Leaves.hide, ``Review.Raw.Leaves.digest,
  ``Review.OuterProof.observerBound,
  ``Review.OuterProof.completeness, ``Review.OuterProof.refusal,
  ``Review.Sender.roundsRisk, ``Review.Sender.nextRisk, ``Review.Sender.terminalRisk,
  ``Review.Sender.irregular, ``Review.Sender.regularAdvance,
  ``Review.OuterProof.challengesBound, ``Review.OuterProof.senderDraws,
  ``Review.OuterProof.replay, ``Review.Sender.nextCorrect, ``Review.Sender.terminalCorrect,
  ``Review.OuterProof.firstStage, ``Review.OuterProof.firstCorrect,
  ``Review.Sender.correct, ``Review.Sender.workLaw, ``Review.Sender.uniqueRounds,
  ``Review.OuterProof.columnAuthentic,
  ``Review.OuterProof.entryBound, ``Review.OuterProof.entryValues, ``Review.OuterProof.entryExact,
  ``Review.OuterProof.authentic, ``Review.OuterProof.disclosed,
  ``Review.OuterProof.freshChallenges, ``Review.OuterProof.adaptiveChallenges,
  ``Review.OuterProof.priorQueries, ``Review.OuterProof.knowledge, ``Ironwood.Online.knowledge, ``Ironwood.Privacy.RS.Query.outerPrivacy, ``Review.check_eq, ``Review.certify,
  ``Review.equation_eq, ``Review.inner_eq, ``Review.transpose_eq, ``Review.start_eq,
  ``Review.publicBits_eq, ``Review.Cost.divide,
  ``Ironwood.Composition.Question.equiv, ``Ironwood.Composition.Question.spec,
  ``Ironwood.Boundary.authenticate_eq, ``Ironwood.Boundary.solve_eq,
  ``Ironwood.Boundary.encode_eq, ``Ironwood.Boundary.carry_eq,
  ``Ironwood.Privacy.Mask.Weights.place_eq,
  ``Ironwood.Boundary.Index.producer, ``Ironwood.Boundary.Index.edges,
  ``Ironwood.Boundary.InnerCheck.verifierKey_eq_iff]

-- Follow the meaning of the public postcondition. Proof terms have
-- already been checked by Lean. Inspect the compiled expressions so
-- implicit arguments, inferred instances and reference aliases count.
def traceReview (file : String) (root : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let some decl := env.find? root | throwError "Missing {root}"
  let loader := [``Review.loadSystem, ``Review.loadVerifier, ``Review.loadSession, ``Review.loadAttempt,
    ``Review.loadRecovery, ``Review.loadWithOuter, ``Review.loadGuarded,
    ``Review.RSM4.Recovery.load, ``Review.RSM4.Recovery.loadSession].contains root
  let contract := decl.isTheorem || root == ``Review.load || loader
  if contract then
    let sig ← Elab.Command.liftTermElabM <| withOptions (fun opts =>
        if root == ``Review.RSM4.Recovery.loadSession then
          (opts.setBool `pp.funBinderTypes true).setBool `pp.proofs true
        else if root == ``Review.loadSystem || root == ``Review.loadVerifier ||
            root == ``Review.RSM4.Recovery.load then
          opts.setBool `pp.funBinderTypes true
        else if loader then opts.setBool `pp.proofs true else opts) do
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
    if root == ``Review.RSM4.Recovery.loadSession &&
        [`Review.RSM4.Simulation, `Review.Simulation, `Review.Rank].any (·.isPrefixOf mod) then
      throwError "The RSM4 contract depends on proof machinery {n} in {mod}"
    -- A finite enumeration and a decision procedure for equality are
    -- unique up to equality. Their implementations cannot affect the game.
    let target := c.type.getForallBody
    let unique := target.isAppOf ``Fintype || target.isAppOf ``DecidableEq
    let deps := if unique then c.type.getUsedConstantsAsSet else c.getUsedConstantsAsSet
    for d in deps do pending := pending.push d
    if [``Ironwood.Security.Opens, ``Review.Cost, ``Review.Key.Satisfies, ``Review.System.Secure,
        ``Review.loadSystem, ``Review.loadVerifier, ``Review.loadSession].contains root then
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
  -- A smaller result must still expose the games. The exact algorithm
  -- belongs in the second reader, with the same games and matrix key.
  if root == ``Review.System.Secure || root == ``Review.loadSystem || root == ``Review.loadVerifier then
    for n in [``Ironwood.Online.Oracle, ``Ironwood.Online.family, ``Ironwood.Online.raw,
        ``Ironwood.Boundary.Reference.Proof] do
      unless seen.contains n == (root != ``Review.System.Secure) do
        throwError "Unexpected dependence on the Recovery model at {root} for {n}"
    for n in [``Drift.Algo.expect, ``Ironwood.Boundary.Reference.maxCalls, ``Review.Knowledge, ``Review.FailureBound,
        ``Review.Cost, ``Ironwood.Security.Opens, ``Review.Key.Satisfies,
        ``Review.System.failure, ``Review.System.real, ``Review.Prefix.Rank.Sampler.run,
        ``Review.Prefix.Rank.Preserves] do
      unless seen.contains n do throwError "{root} lost {n}"
    unless seen.contains ``Review.verify == (root == ``Review.loadVerifier) do
      throwError "Unexpected verifier dependency in {root}"
    for n in [``Review.prove, ``Review.Prefix.Rank.simulate, ``Ironwood.Boundary.Placement.check,
        ``Ironwood.Boundary.Placement.fit?, ``Ironwood.Boundary.Placement.covers,
        ``Ironwood.R1CS.ChipCircuit.toInstance, ``Ironwood.Recovery.Certificate,
        ``Ironwood.Recovery.OpeningPlan, ``Ironwood.Boundary.Placement.live] do
      if seen.contains n then throwError "{root} now depends on {n}"
  -- Check each guarantee separately. A dependency in another conjunct
  -- must not conceal a weaker game, even when the HTML reader is disabled.
  let required := match root with
    | ``Review.RSM4.Recovery.loadSession =>
      [``Review.RSM4.Recovery.Knowledge, ``Review.RSM4.Recovery.Complete,
       ``Review.RSM4.Recovery.ZeroKnowledge, ``Review.RSM4.Recovery.Session]
    | ``Review.RSM4.Recovery.load =>
      [``Review.RSM4.Recovery.Knowledge, ``Review.RSM4.Recovery.verify, ``Review.check,
       ``Review.Cost, ``Review.FailureBound, ``Ironwood.Security.Opens]
    | ``Review.RSM4.Recovery.Complete =>
      [``Review.RSM4.Recovery.sender, ``Review.Attempt.send, ``Review.RSM4.Recovery.verify,
       ``Ironwood.Boundary.Placement.covers, ``Ironwood.R1CS.ChipCircuit.Satisfies]
    | ``Review.RSM4.Recovery.ZeroKnowledge =>
      [``Review.RSM4.Recovery.realView, ``Review.RSM4.Recovery.sender, ``Review.Attempt.send,
       ``Review.Prefix.Rank.Sampler.run, ``Review.Prefix.Rank.Preserves, ``Review.Prefix.yes,
       ``Ironwood.Boundary.Reference.maxCalls, ``Ironwood.Boundary.Placement.covers,
       ``Ironwood.R1CS.ChipCircuit.Satisfies]
    | ``Review.RSM4.Recovery.observerBound =>
      [``Review.RSM4.Recovery.realView, ``Review.RSM4.Recovery.releasedView, ``Review.RSM4.Recovery.sender]
    | ``Review.RSM4.Transcript.adaptive =>
      [``Review.RSM4.Transcript.real, ``Review.RSM4.Transcript.simulate, ``Review.RSM4.Transcript.watch]
    | _ => []
  unless required.isEmpty do
    -- The verifier adjusts link weights without encoding a witness.
    let shear := if root == ``Review.RSM4.Recovery.load then
      ``Ironwood.Outer.Shear.correction else ``Ironwood.Outer.Shear.code
    for n in required ++ [``Review.RSM4.primaryTaps, ``Review.RSM4.secondaryTaps,
        shear, ``Drift.Algo.expect] do
      unless seen.contains n do throwError "{root} lost {n}"
  IO.FS.writeFile s!"../target/{file}-types.json" (Json.arr signatures).compress
  let data := String.intercalate "\n" (spans.qsort (· < ·)).toList
  IO.FS.writeFile s!"../target/{file}-deps.txt" (data ++ "\n")

run_cmd do
  traceReview "review" ``Review.Secure
  traceReview "opening" ``Ironwood.Security.Opens
  traceReview "cost" ``Review.Cost
  traceReview "equations" ``Review.Key.Satisfies
  traceReview "games" ``Review.System.Secure
  traceReview "recovery-system" ``Review.loadSystem
  traceReview "system-verifier" ``Review.loadVerifier
  traceReview "recovery-session" ``Review.loadSession
  traceReview "recovery-complete" ``Review.loadRecovery
  traceReview "recovery-attempt" ``Review.loadAttempt
  traceReview "recovery-observer" ``Review.RecoveryObserver.replace
  traceReview "security" ``Review.load
  traceReview "outer-knowledge" ``Review.OuterProof.knowledge
  traceReview "outer-prover" ``Review.OuterProof.challengesBound
  traceReview "outer-replay" ``Review.OuterProof.replay
  traceReview "outer-complete" ``Review.OuterProof.completeness
  traceReview "outer-observer" ``Review.OuterProof.observerBound
  traceReview "outer-privacy" ``Review.Forest.outerPrivacy
  traceReview "outer-commitments" ``Review.Forest.commitments
  traceReview "outer-agreement" ``Review.Fields.agreement
  traceReview "outer-draw" ``Review.Fields.recoveryFieldBound
  traceReview "outer-law" ``Review.Fields.publicLaw
  traceReview "outer-attempt" ``Review.Fields.attemptPrivacy
  traceReview "outer-guarded" ``Review.loadGuarded
  traceReview "outer-joint" ``Review.loadWithOuter
  traceReview "rsm4-observer" ``Review.RSM4.Recovery.observerBound
  traceReview "rsm4-session" ``Review.RSM4.Recovery.loadSession
  -- The reader checks the union of these four traces against loadSession.
  traceReview "rsm4-instance" ``Review.RSM4.Recovery.Session
  traceReview "rsm4-honest" ``Review.RSM4.Recovery.Complete
  traceReview "rsm4-zk" ``Review.RSM4.Recovery.ZeroKnowledge
  traceReview "rsm4-recovery" ``Review.RSM4.Recovery.load
  traceReview "rsm4-knowledge" ``Review.RSM4.knowledge
  traceReview "rsm4-complete" ``Review.RSM4.Honest.completeness
  traceReview "rsm4-publish" ``Review.RSM4.Honest.refusal
  traceReview "rsm4-privacy" ``Review.RSM4.privacy
  traceReview "rsm4-shared" ``Review.RSM4.Transcript.adaptive
  traceReview "rsm4-refusal" ``Review.RSM4.refusal
  traceReview "rsm4-field" ``Review.RSM4.fieldLoss

#check Review.OuterProof.knowledge
#check Review.load
#print Review.Guarantees
#print Ironwood.Boundary.Private
#print Review.Secure
#print Review.Knowledge
#print Review.FailureBound
