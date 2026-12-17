import Lean
import Review.Load

open Lean
set_option maxHeartbeats 0

example (A : Type) : Subsingleton (Fintype A) := inferInstance
example (A : Type) : Subsingleton (DecidableEq A) := inferInstance
noncomputable example : IO {k : Review.Key // ∀ layout, Review.Knowledge (Review.verify k layout)} := Review.load

run_cmd auditAxioms [``Review.load, ``Review.check_eq, ``Review.certify,
  ``Review.equation_eq, ``Review.inner_eq, ``Review.transpose_eq, ``Review.start_eq,
  ``Review.publicBits_eq, ``Review.Cost.divide,
  ``Ironwood.Composition.Question.equiv, ``Ironwood.Composition.Question.spec,
  ``Ironwood.Boundary.RSM3.authenticate_eq, ``Ironwood.Boundary.RSM3.solve_eq,
  ``Ironwood.Boundary.RSM3.encode_eq, ``Ironwood.Boundary.RSM3.carry_eq,
  ``Ironwood.Privacy.Mask.Weights.place_eq,
  ``Ironwood.Boundary.Index.producer, ``Ironwood.Boundary.Index.edges,
  ``Ironwood.Boundary.RSM3.InnerCheck.verifierKey_eq_iff]

-- Follow the meaning of the public postcondition. Proof terms have
-- already been checked by Lean. Inspect the compiled expressions so
-- implicit arguments, inferred instances and reference aliases count.
private def collectReview (root : Name) (file : String) (reader : Bool) :
    Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let some decl := env.find? root | throwError "Missing {root}"
  let mut pending := decl.type.getUsedConstantsAsSet.toList.toArray
  if reader && !pending.contains ``Review.Secure then
    throwError "Loader lost the security postcondition"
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
    -- A finite enumeration and a decision procedure for equality are
    -- unique up to equality. Their implementations cannot affect the game.
    let target := c.type.getForallBody
    if target.isAppOf ``Fintype || target.isAppOf ``DecidableEq then
      for d in c.type.getUsedConstantsAsSet do pending := pending.push d
      continue
    if let .opaqueInfo _ := c then throwError "Opaque dependency {n}"
    let pos ← findDeclarationRanges? n
    let a := pos.map (fun p => p.range.pos.line) |>.getD 0
    let b := pos.map (fun p => p.range.endPos.line) |>.getD 0
    if reader && a > 0 && (c.isDefinition || c.isInductive) && !env.isProjectionFn n then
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
        ("module", toJson mod.toString), ("line", toJson a),
        ("name", toJson (privateToUserName n).toString), ("signature", toJson sig),
        ("uses", toJson (uses.mergeSort (· < ·)))])
    spans := spans.push s!"{mod} {a} {b} {n}"
    for d in c.getUsedConstantsAsSet do pending := pending.push d
  if reader then IO.FS.writeFile "../target/review-types.json" (Json.arr signatures).compress
  let data := String.intercalate "\n" (spans.qsort (· < ·)).toList
  IO.FS.writeFile file (data ++ "\n")

run_cmd do
  collectReview ``Review.load "../target/review-deps.txt" true
  collectReview ``Ironwood.Boundary.RSM3.Reference.knowledge_soundness "../target/reference-deps.txt" false

#check Review.load
#print Review.Secure
#print Review.Knowledge
#print Review.KnowledgeSound
