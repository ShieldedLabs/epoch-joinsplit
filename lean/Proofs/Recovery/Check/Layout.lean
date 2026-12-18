import Proofs.Hash.Sinsemilla.Sequential.Soundness
import Proofs.Recovery.Certificate
import Proofs.Compiler.Wiring.PackedPorts
import Proofs.Transaction.Root.HashDomains
import Proofs.Curve.VariableBase.Loop.Placement
import Proofs.Curve.VariableBase.Wires
import Proofs.Transaction.Notes.PrivateChildren
import Proofs.Curve.FixedBase.FieldPlacement
import Proofs.Hash.Poseidon.Arithmetic.Opening
import Proofs.Curve.Addition.Batch
import Proofs.Curve.VariableBase.Loop.Result
import Proofs.Hash.Blake2b.ExportCheck
import Proofs.Arithmetic.Reduction.Ports
import Proofs.Hash.Poseidon.Boundary
import Proofs.Transaction.Inputs.NullifierScalar
import Proofs.Hash.Sinsemilla.Positional.Export
import Proofs.Transaction.Notes.Export
import Proofs.Recovery.Check.Copies
import Proofs.Recovery.Check.FieldFrames
import Circuit.JoinSplit

/-! A proof-producing check of the batched Recovery kernel. Candidate indexes
are untrusted. Certificates inspect matrices and physical copy lanes. -/
open Ironwood.R1CS Ironwood.R1CS.Circuit Ironwood.R1CS.Circuit.JoinSplit

private def resultStart (defs : Array ChipDef) (name : String) (offset width : Nat) : Option Nat := do
  let d ← defs.find? (fun d => d.body.name == name)
  let #[p] ← d.output[offset]? | none
  guard ((List.range width).all (fun k => d.output[offset+k]? == some #[p+k]))
  pure p

private def groups (C : ChipCircuit) (defs : Array ChipDef) (rootName : String) : Option (TransferInputs.Members C) := do
  let get := PoseidonProof.groupByName C
  let pins : ReturnPins := ⟨← resultStart defs "jsKeys" 255 255, ← resultStart defs "jsKeys" 510 255, ← resultStart defs "jsKeys" 765 255,
    ← resultStart defs "jsInput" 0 255, ← resultStart defs "jsInput" 255 255, ← resultStart defs "jsInput" 510 64,
    ← resultStart defs "jsInput" 574 255, ← resultStart defs "jsOutput" 0 255, ← resultStart defs "jsOutput" 255 64⟩
  let root ← get rootName
  let path ← get "jsPath"
  let balance ← get "jsBalance"
  let key ← get "jsKeys"
  let input ← get "jsInput"
  let output ← get "jsOutput"
  return ⟨⟨⟨root.group,key.group,input.group,output.group,path.group,balance.group,pins⟩,
    root.member,path.member,balance.member⟩,key.member,input.member,output.member⟩

def RecoveryLayout.hashPorts (l : CircuitLayout) (name : String) : IO (PositionalPorts.Message × Nat) := do
  let some d := l.defs.find? (fun d => d.body.name == name) | throw (IO.userError s!"missing {name} definition")
  let [sq] := (d.calls.filter (fun c => c.callee == "pallasSquare")).toList
    | throw (IO.userError s!"expected a single square of the Sinsemilla hash's x-coordinate in {name}")
  let some (Arg.bound #[hashPin]) := sq.args[0]? | throw (IO.userError s!"missing {name} hash result")
  unless sq.args == ArgBus.ofBus (Array.ofFn (fun k : Fin 255 => #[hashPin+k.val])) do
    throw (IO.userError s!"incorrect {name} hash x-coordinate wiring")
  let m ← if name == "jsKeys" then do
    let some ak := resultStart l.defs name 0 255 | throw (IO.userError "missing key hash ak input")
    let some nk := resultStart l.defs name 255 255 | throw (IO.userError "missing key hash nk input")
    pure (PositionalPorts.Message.keys ak nk)
  else do
    let some psi := resultStart l.defs name 510 255 | throw (IO.userError "missing note hash psi input")
    pure (.note psi)
  return (m,hashPin)

private def chordConstructor (f : PositionalPorts.ChordFamily C)
    (embedded : Option (ChordFrame.InlineSquare f.member.group.body f.l)) :=
  match embedded with
  | some cert => ChordFrame.embeddedSquareWriter f.member.group.body f.l cert.schedule
  | none => ChordFrame.externalSquareWriter f.member.group.body f.l

private def checkedVariableSteps (l : CircuitLayout) (ports : RecoveryBlake2.PortIndex)
    (mul : PointFrame.CertifiedArithmetic l.circuit .mul) (sqr : PointFrame.CertifiedArithmetic l.circuit .square) :
    IO (Array (TransferProof.ProductProof l.circuit) × VariableBase.GLV.Batch l.circuit) := do
  let C := l.circuit
  let some digit := VariableBase.Digit.register C l.defs | throw (IO.userError "incorrect signed GLV digit frame")
  IO.println s!"Checked all 765 declared output bits of the signed GLV lookup used by {digit.member.group.invocations} invocations."
  let some g := PoseidonProof.groupByName C "jsVariable" | throw (IO.userError "missing variable multiplier")
  let some d := l.defs.find? (·.body.name=="jsVariable") | throw (IO.userError "missing variable output bus")
  let some addition := PositionalPorts.registerAddition C l.defs | throw (IO.userError "incorrect complete addition gates")
  let some uses := PoseidonProof.collectCalls l (·=="jsVariable") (fun _ => true) | throw (IO.userError "missing GLV children")
  let some arithmetic := PoseidonProof.arithmeticCalls l (["jsChord","jsDoubleAdd","pallasAddValidated"].contains ·)
    | throw (IO.userError "missing GLV field calls")
  let mut children : Std.HashSet (String × Nat) := {}
  let mut groups : Std.HashMap Nat (Array PoseidonProof.ChildUse) := {}
  for a in uses do
    children := children.insert (a.site.callee,a.childIndex)
    groups := groups.insert a.parentIndex ((groups[a.parentIndex]?.getD #[]).push a)
  let fields := arithmetic.filter fun a => children.contains (a.parent.body.name,a.parentIndex)
  let mut fieldGroups : Std.HashMap (String × Nat) (Array PoseidonProof.ChildUse) := {}
  for a in fields do
    let id := (a.parent.body.name,a.parentIndex)
    fieldGroups := fieldGroups.insert id ((fieldGroups[id]?.getD #[]).push a)
  let some fourAdd := VariableBase.FourAdd.register C l.defs | throw (IO.userError "incorrect tuned double-add gates")
  let some split := PoseidonProof.groupByName C "jsSplit" | throw (IO.userError "missing tuned split")
  let some splitDef := l.defs.find? (·.body.name=="jsSplit") | throw (IO.userError "missing tuned split definition")
  let ops : VariableBase.Four.Ops C := ⟨ports,ports,mul,sqr,addition,fourAdd,digit,split,splitDef,fun i => groups[i]?.getD #[],fun n i => fieldGroups[(n,i)]?.getD #[]⟩
  let mut proofs := #[]
  for i in [:g.group.invocations] do
    let some proof := VariableBase.Four.result ops g i d.output
      | throw (IO.userError s!"incorrect four-way GLV variable-base multiplication in invocation {i}")
    proofs := proofs.push ⟨g.group,i,d.output,proof.down⟩
  IO.println "Certified both four-way scalar multiplications against the input point, scalar and declared output."
  let some glv := VariableBase.GLV.load? g ops | throw (IO.userError "incorrect GLV digit placements or copies")
  return (proofs,glv)

open Ironwood.Recovery

private def buildOpening {C : ChipCircuit} (m : TransferInputs.Members C)
    (root : TransferProof.RootFacts C m.groups) (hash note : PoseidonProof.GroupMember C)
    (treeDef nd kd : ChipDef) (cm : Nat) (prf : TransferPrf.Groups C) (ix : RecoveryLayout.CopyIndex)
    (place : Tuned.Placement C) (children : ChildPlan m note cm ix.find) (batch : PositionalPorts.CachedDouble.Batch C)
    (wiring : ∀ q, batch.Checked m.groups.keys note.group q) :
    IO (PLift (Nonempty (OpeningConstruction C m.groups root.copies batch))) := do
  let g := m.groups
  let ports := ix.find
  let some paths := Path.certifyPaths m.toMembers hash treeDef ports ix.constants
    | throw (IO.userError "cannot construct the paths and signed balance")
  let some joint := TransferPrf.certify m.toMembers paths prf
    | throw (IO.userError "cannot place the key and note expansions with both paths")
  let some notes := NoteParent.certify m.toMembers paths prf joint.down note nd cm ports
    | throw (IO.userError "cannot place the four note frames")
  let some keys := KeyParent.certify m.toMembers paths prf note ⟨g.keys,m.keyMember⟩ nd kd cm
    (keyLayout g) ports notes.down
    | throw (IO.userError "cannot place the key frame with the notes and expansions")
  if ok : TransferInputs.rootABI g kd ∧ TransferInputs.copyChecks C g note.group nd ports ∧
      Tuned.extra C g kd root.copies 1024 then
    let some parents := TransferInputs.certifyParents m paths prf note nd kd cm (keyLayout g) ports
      keys.down ok.1 root.copies root.flows root.published
      | throw (IO.userError "cannot construct the root and four note callers")
    let some move := TransferInputs.openingMotion? m paths prf note nd kd cm (keyLayout g) ports
      ok.1 root.copies root.flows root.published ports ok.2.1
      | throw (IO.userError "cannot preserve the opening across child placements")
    let some apart := (if ok : children.Apart batch (TransferInputs.openingGroups paths prf note.group)
        then some (PLift.up ok) else none)
      | throw (IO.userError "overlapping transaction, hash, curve or permutation invocations")
    let plan : OpeningPlan C g := ⟨hash.group,ports,ix.constants,paths,prf,note,nd,kd,cm,m,rfl,children⟩
    let some covered := (if h : PoseidonProof.Invocation.covers C (plan.schedule batch)
        then some (PLift.up h) else none)
      | throw (IO.userError s!"incomplete invocation coverage with {(plan.schedule batch).length} writes")
    IO.println s!"Checked coverage of the entire circuit with {(plan.schedule batch).length} scheduled invocations."
    let some returns := (if h : ∀ i, (plan.fixedCaller i).Checked (children.fixed.scalars.use i)
        then some (PLift.up h) else none)
      | throw (IO.userError "incorrect fixed-base caller, scalar or result connections")
    IO.println "Checked the 510 return bits of each of the nine fixed-base products."
    let some blind := (if h : children.blind.Checked g note.group cm then some (PLift.up h) else none)
      | throw (IO.userError "incorrect final blinding addition operands or result connections")
    IO.println "Checked eight final additions, their seven cached squares and their caller connections."
    let some copies := (if h : Marks.complete C (plan.sweepCopies root.copies batch).marks
        then some (PLift.up h) else none)
      | throw (IO.userError "uncovered physical copy equation in opening construction")
    IO.println s!"Checked every nonempty lane of all {C.ports.size} stored copy ports."
    return ⟨⟨⟨plan,covered.down,copies.down,wiring,returns.down,blind.down,ok.2.2,fun valid => TransferInputs.withNoteCalls parents.down ports ok.2.1 valid,
      children.install batch (note:=note) move.down place.words apart.down⟩⟩⟩
  else throw (IO.userError "incorrect key, note or public copy addresses for witness construction")

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def RecoveryLayout.verify (l : CircuitLayout) (params : Parameters)
    (paramCert : ParameterCheck.check params 8 true) (ix : RecoveryLayout.CopyIndex)
    (batch : PositionalPorts.CachedDouble.Batch l.circuit) :
    IO {r : Tuned.Checked l.circuit // Nonempty (OpeningConstruction l.circuit r.groups r.root.copies batch)} := do
  let C := l.circuit
  let width := 8
  let tuned := true
  let some place := Tuned.placement? C | throw (IO.userError "invalid packed word, packet, port or pin bounds")
  let ports := ix.find

  -- Certify the curve and permutation programs before checking their callers.
  let some additionFamily := PositionalPorts.registerAddition C l.defs
    | throw (IO.userError "invalid Pallas point-addition controls, slope equations, coordinates or return pins")
  let some additionWriter := PointFrame.honestAddition additionFamily
    | throw (IO.userError "incomplete validated-addition gate schedule")
  let additionGroup := additionFamily.member.group
  IO.println s!"Checked the controls, slope equation, coordinate arithmetic and all 510 return bits for {additionGroup.invocations} Pallas additions."
  let some chordFamily := PositionalPorts.registerChord C l.defs
    | throw (IO.userError "invalid chord group, branch predicates, field subtractions or return pins")
  let chord := chordFamily.member.group
  let chordDef := chordFamily.chip
  let chordLayout := chordFamily.l
  unless ChordFrame.controlSchedule chord.body chordFamily.c do
    throw (IO.userError "chord control gates do not support the checked honest witness schedule")
  IO.println s!"Checked the branch predicates, slope, coordinate subtractions and all 510 return bits for {chord.invocations} chords."
  let some permutation := PoseidonProof.fromFrames l.defs tuned
    | throw (IO.userError "could not read the Poseidon round constants and matrices")
  let model : PLift (permutation.check RecoveryJoinSplit.Orchard.parameters = true) ←
    if h : permutation.check RecoveryJoinSplit.Orchard.parameters then pure ⟨h⟩
    else throw (IO.userError "Poseidon transformed round constants or linear layers disagree with Orchard")
  IO.println "Checked the coordinate changes, round constants and MDS identities for all 64 Poseidon rounds."
  let some roundSites := PoseidonProof.sites C l.defs tuned
    | throw (IO.userError "could not locate the two nullifier permutation schedules")
  let some full := l.defs.find? (·.body.name == "jsPoseidonFull")
    | throw (IO.userError "missing full Poseidon program")
  let some fullGroup := C.groups.find? (·.body.name == "jsPoseidonFull")
    | throw (IO.userError "missing full Poseidon group")
  let program := PoseidonProof.full (permutation.round 0).mix tuned
  unless program.check {full with body := fullGroup.body} do
    throw (IO.userError "incorrect field instructions in jsPoseidonFull")
  IO.println "Checked the full Poseidon round gates, arithmetic calls and return pins."
  for site in roundSites do
    unless site.check permutation C ports do
      throw (IO.userError s!"incorrect Poseidon ports on input {site.side}, round {site.index.val}")
  IO.println "Bound the state, constants, sparse coefficients and results of all 128 Poseidon round invocations."
  let some arithmetic := PoseidonProof.arithmeticCalls l
    | throw (IO.userError "could not identify all Poseidon field arithmetic invocations")
  for use in arithmetic do
    unless use.check C ports do
      throw (IO.userError s!"incorrect {use.site.callee} wiring in {use.parent.body.name}")
  IO.println s!"Checked {arithmetic.size} Poseidon arithmetic child invocations."


  let total := C.groups.foldl (fun n g => n+g.invocations) 0
  IO.println s!"Checking {total} invocations in {C.groups.size} compiled frame groups and {C.ports.size} packed copy ports."

  -- Bind the input frame to its note, Poseidon and nullifier operands.
  let some topMembers := groups C l.defs "RecoveryJoinSplit" | throw (IO.userError "missing Recovery frame group")
  let members := topMembers.toMembers
  let g := members.groups
  let some input := l.defs.find? (fun d => d.body.name == "jsInput") | throw (IO.userError "missing input definition")
  let some poseidon := input.calls.find? (fun c => c.callee == "jsPoseidon") | throw (IO.userError "missing Poseidon invocation")
  let some note := input.calls.find? (fun c => c.callee == "jsNote") | throw (IO.userError "missing note invocation")
  let some nfBase := input.calls.find? (fun c => c.callee == "jsFixedNullifier") | throw (IO.userError "missing nullifier-base invocation")
  let some (Arg.bound #[z]) := nfBase.args[0]? | throw (IO.userError "missing nullifier scalar")
  unless nfBase.args == ArgBus.ofBus (Array.ofFn fun i : Fin 255 => #[z+i.val]) do
    throw (IO.userError "unexpected nullifier scalar pins")
  let x := poseidon.retPin
  let y := note.retPin+510
  let some addGate := FieldAdd.locate g.input.body x y z RecoveryJoinSplit.baseModulus
    | throw (IO.userError "missing nullifier field addition")
  unless FieldAdd.check g.input.body addGate x y (z-513) (z-257) z RecoveryJoinSplit.baseModulus do
    throw (IO.userError "incorrect nullifier field addition")
  let getGroup := fun name => C.groups.find? (fun f => f.body.name == name)
  let some poseidonGroup := getGroup "jsPoseidon" | throw (IO.userError "missing Poseidon frame")
  let some noteGroup := getGroup "jsNote" | throw (IO.userError "missing note frame")
  let some nfGroup := getGroup "jsFixedNullifier" | throw (IO.userError "missing fixed-base nullifier frame")
  let some psi := resultStart l.defs "jsNote" 510 255 | throw (IO.userError "missing note psi pins")
  let some edges := PoseidonProof.boundaries l.defs g.input poseidonGroup g.pins.rho
    | throw (IO.userError "incorrect Poseidon input or final extraction")
  for edge in edges do
    unless edge.check C ports do
      throw (IO.userError s!"incorrect nk, rho or permutation result on input {edge.side}")
  let fields ← RecoveryLayout.fieldFrames l permutation
  let mul := fields.mul
  let sqr := fields.square

  -- Check both variable-base products and the private note points.
  let (variableProofs,glv) ← checkedVariableSteps l ports mul sqr
  let some privateUses := PoseidonProof.arithmeticCalls l (["jsInput","jsOutput"].contains ·)
    | throw (IO.userError "could not locate private point arithmetic")
  let some noteMember := PoseidonProof.groupByName C "jsNote" | throw (IO.userError "missing note commitment frame")
  unless g.keys.invocations == 1 && noteMember.group.invocations == 4 do
    throw (IO.userError "unexpected Sinsemilla caller count")
  let some wiring := batch.checkWiring? g.keys noteMember.group
    | throw (IO.userError "incorrect Sinsemilla digit, accumulator, product or result wires")
  IO.println "Checked all five Sinsemilla chains for extraction and witness construction."
  let some noteUses := PoseidonProof.collectCalls l (["jsInput","jsOutput"].contains ·) (["jsNote","jsVariable"].contains ·)
    | throw (IO.userError "could not locate note operands and the input diversified-key multiplier")
  let mut inputSources : Array (NoteInput.InputSource C) := #[]
  let mut outputSources : Array (NoteInput.OutputSource C) := #[]
  for isOutput in [false,true] do
    let name := if isOutput then "jsOutput" else "jsInput"
    let some m := PoseidonProof.groupByName C name | throw (IO.userError s!"missing {name} point checks")
    unless m.group.invocations == 2 do throw (IO.userError s!"unexpected {name} invocation count")
    for i in [:m.group.invocations] do
      let uses := privateUses.filter (fun a => a.parentIndex == i && a.parent.body.name == name)
      let children := noteUses.filter (fun a => a.parentIndex == i && a.parent.body.name == name)
      let j := 2*i+isOutput.toNat
      let some note := children.find? (fun a => a.site.callee == "jsNote" && a.childIndex == j)
        | throw (IO.userError s!"missing note for {name} invocation {i}")
      let frame : NoteInput.Inst C := ⟨m,noteMember,i,j⟩
      let check := fun site => PrivatePoint.verify m site i ports uses mul sqr
      if isOutput then
        let some gd := check NoteInput.outputGd | throw (IO.userError "invalid output diversifier base")
        let some pk := check NoteInput.outputPk | throw (IO.userError "invalid output recipient point")
        let some proof := NoteInput.verifyOutput frame ports note gd.down pk.down
          | throw (IO.userError "incorrect output note arguments")
        outputSources := outputSources.push ⟨frame,note,proof.down⟩
      else
        let some gd := check VariableBase.inputGd | throw (IO.userError "invalid input diversifier base")
        let some variableUse := children.find? (fun a => a.site.callee == "jsVariable")
          | throw (IO.userError "missing input recipient multiplier")
        let some proof := NoteInput.verifyInput frame ports note variableUse gd.down
          | throw (IO.userError "incorrect input scope, variable-base multiplier or note arguments")
        inputSources := inputSources.push ⟨frame,note,variableUse,proof.down⟩
  IO.println "Certified all six private points and all four note argument buses, including both viewing-key selectors and variable-base caller links."

  -- Connect every permutation round to the certified arithmetic frames.
  let library : Array (PoseidonProof.Registered C) :=
    #[BinaryWords.registered mul, BinaryWords.registered sqr, fields.matrix]
  let some perm := l.defs.find? (fun d => d.body.name == "jsPoseidon") | throw (IO.userError "missing permutation")
  let some honestRounds := PoseidonProof.RoundBatch.load? permutation roundSites tuned (some fields.fusedWriter)
    | throw (IO.userError "could not construct the 128 disjoint Poseidon round invocations")
  let some honestPermutations := PoseidonProof.PermutationBatch.load? honestRounds perm tuned
    | throw (IO.userError "could not build the two nullifier permutation parents")
  let some links := PoseidonProof.RoundConnections.load? honestPermutations ports
    | throw (IO.userError "inconsistent round arguments or returns on the constructed permutation parents")
  let some (boundary : PLift (PoseidonProof.boundaryChecks honestPermutations g ports=true)) :=
      (if ok : PoseidonProof.boundaryChecks honestPermutations g ports then some ⟨ok⟩ else none)
    | throw (IO.userError "inconsistent nullifier key, rho or Poseidon result on the constructed inputs")
  IO.println "Certified complete packed witnesses for the 128 Poseidon rounds at their compiled invocation addresses."
  let mut nfScalars : Array (NoteInput.NullifierOperand C) := #[]
  let some scalarInput := PoseidonProof.groupByName C "jsInput" | throw (IO.userError "missing input frame")
  for side in [:2] do
    let some trace := PoseidonProof.verifyPermutation C permutation ports
        ports side roundSites perm library arithmetic (some fields.fused)
      | throw (IO.userError s!"could not certify the 64-round Poseidon trace for input {side}")
    let scalar : PoseidonProof.ScalarSite := ⟨scalarInput.group,side,g.pins.rho,⟨noteGroup,2*side,psi⟩,
      ⟨nfGroup,side,1⟩,addGate,x,y,z⟩
    let links : Copies := fun a b => ports [a,b]
    let some cert := PoseidonProof.certifyScalar model.down trace scalar scalarInput.member links
      | throw (IO.userError s!"could not bind the Orchard nullifier scalar for input {side}")
    let some operand := NoteInput.verifyOperand scalar cert.down links
      | throw (IO.userError "missing nullifier scalar at its caller")
    nfScalars := nfScalars.push operand
  IO.println "Certified both complete Poseidon permutations and the exact Poseidon(nk, rho) + psi scalars at the fixed-base multiplier."

  -- Check complete additions and the chord calls, including inline squares.
  let some calls := PoseidonProof.arithmeticCalls l (· == "pallasAddValidated")
    | throw (IO.userError "could not trace the point-addition arithmetic calls")
  for i in [:additionGroup.invocations] do
    unless (PointFrame.invocation? ports
        additionGroup i calls mul sqr).isSome do
      throw (IO.userError s!"incorrect child field equations or operands in point addition {i}")
  IO.println s!"Bound {calls.size} Pallas point-addition products and squares to their field certificates."
  let some mw := fields.mulWriter.ports? | throw (IO.userError "missing multiplication port writer")
  let some sw := fields.squareWriter.ports? | throw (IO.userError "missing square port writer")
  let writers : PoseidonProof.ArithmeticFamilies C := ⟨PoseidonProof.PortProduct.writer mw,PoseidonProof.PortProduct.writer sw,some fields.matrixWriter⟩
  let some poseidonArithmetic := PoseidonProof.ArithmeticBatch.load? honestPermutations writers arithmetic ports
    | throw (IO.userError "could not bind and jointly construct every external Poseidon arithmetic child")
  let nullifiers : Nullifiers C g ports ← if covered : poseidonArithmetic.covers arithmetic then
      pure ⟨permutation,model.down,honestRounds,honestPermutations,links,boundary.down,
        poseidonArithmetic,arithmetic,covered⟩
    else throw (IO.userError "incomplete Poseidon arithmetic child coverage")
  let groups : PointFrame.AdditionGroups C := ⟨additionWriter,mw,sw⟩
  let some addresses := PointFrame.additionInvocations groups.parent.member.group.invocations calls
    | throw (IO.userError "missing validated-addition field invocation")
  let some placement := PointFrame.checkPlacement groups addresses ports
    | throw (IO.userError "validated-addition witness placements overlap or differ from the exported copy lanes")
  IO.println s!"Certified joint witnesses for {4*additionGroup.invocations} addition and field frame invocations, including {2040*additionGroup.invocations} physical copy lanes."
  let some cert := ChordFrame.inlineSquare? {chordDef with body := chord.body} chordLayout
    | throw (IO.userError "incorrect embedded residue square in the chord frame")
  let embedded := some cert
  let some chordWriter := chordConstructor chordFamily embedded | throw (IO.userError "chord square lacks a witness constructor")
  unless chordLayout.honestTail chord.body do
    throw (IO.userError "chord square, coordinate selectors or padding cannot be constructed on this export")
  IO.println "Certified complete packed chord-parent witnesses and all returned bits for every admissible pair of curve points."
  let some chordCalls := PoseidonProof.arithmeticCalls l (· == "jsChord")
    | throw (IO.userError "could not trace chord field invocations")
  for i in [:chord.invocations] do
    unless (ChordFrame.invocation? ports chord i
        chordLayout chordCalls mul sqr embedded).isSome do
      throw (IO.userError s!"incorrect field operands or returns in chord {i}")
  IO.println s!"Certified field operations for all {chord.invocations} chords."

  -- Check the four fixed bases and all calls that add commitment randomness.
  let some fixedUses := PoseidonProof.collectCalls l (·.startsWith "jsFixed")
      (["jsChord","pallasAddValidated"].contains ·)
    | throw (IO.userError "could not trace fixed-base additions")
  let additionCalls : FixedLookup.CallFamilies C := ⟨additionFamily,chordFamily,mul,sqr,embedded,
    ports,ports,ports,calls,chordCalls⟩
  let some fixedParents := PoseidonProof.collectCalls l (["jsKeys","jsNote","jsInput"].contains ·)
      (·.startsWith "jsFixed")
    | throw (IO.userError "could not locate fixed-base operands in key, note and input frames")
  let some blindingUses := PoseidonProof.collectCalls l (["jsKeys","jsNote","jsInput"].contains ·)
      (["pallasSquare","pallasAddValidated"].contains ·)
    | throw (IO.userError "could not trace the final curve additions")
  let mut spendProduct : Option (KeyDerivation.Product C) := none
  let mut fixedSites : Array (FixedLookup.ScalarUse C params width ports) := #[]
  let mut fixedCount := 0
  let mut blindings : Array (NoteInput.Blind C) := #[]
  for base in List.finRange 4 do
    let some f := FixedLookup.register C params width base l.defs
      | throw (IO.userError s!"incorrect Orchard fixed-base windows in {FixedLookup.name base}")
    let some writer := FixedLookup.frameWriter? f
      | throw (IO.userError s!"could not construct the fixed scalar frame {FixedLookup.name base}")
    for i in [:f.member.group.invocations] do
      let some cert := FixedLookup.verifyMultiplier f additionCalls paramCert
          (by decide) i fixedUses |
        throw (IO.userError s!"incorrect scalar accumulation in {FixedLookup.name base} invocation {i}")
      let some parent := fixedParents.find? (fun a => a.child.body.name == FixedLookup.name base && a.childIndex == i)
        | throw (IO.userError s!"missing caller of {FixedLookup.name base} invocation {i}")
      let some (Arg.bound #[operand]) := parent.site.args[0]? | throw (IO.userError "missing fixed-base operand")
      let some fixedSite := FixedLookup.scalarUse? f writer.down ports parent operand
        | throw (IO.userError "incorrect fixed-base multiplier argument placement")
      fixedSites := fixedSites.push fixedSite
      let some returned := FixedLookup.verifyCaller f cert.down
          ports parent operand |
        throw (IO.userError s!"incorrect operand or return wiring in caller of {FixedLookup.name base}")
      if base.val == 0 then
        spendProduct := some ⟨parent.parent,parent.parentIndex,base,operand,parent.site.retPin,returned.down⟩
      else
        let siblings := blindingUses.filter (fun a => a.parent.body.name == parent.parent.body.name &&
          a.parentIndex == parent.parentIndex)
        let some use := siblings.find? (fun a => a.site.callee == "pallasAddValidated" &&
          a.site.args[510]? == some (.bound #[parent.site.retPin]))
          | throw (IO.userError "missing addition of the fixed-base result")
        let some (Arg.bound #[left]) := use.site.args[0]? | throw (IO.userError "missing additive input")
        let some (Arg.bound #[square]) := use.site.args[1020]? | throw (IO.userError "missing cached square")
        let some sum := FixedLookup.verifyBlinded additionCalls ports
            siblings parent.parent parent.parentIndex left parent.site.retPin square use base operand returned.down |
          throw (IO.userError s!"incorrect blinded curve sum in {parent.parent.body.name}")
        blindings := blindings.push ⟨parent.parent,parent.parentIndex,left,use.site.retPin,base,operand,sum.down⟩
      fixedCount := fixedCount+1
  let some fixedBatch := FixedLookup.scalarBatch? fixedSites
    | throw (IO.userError "fixed-base frame invocations do not have distinct addresses")
  let some addChild := FixedLookup.addChild? additionWriter | throw (IO.userError "unexpected validated-addition result bus")
  let some chordChild := FixedLookup.chordChild? chordFamily chordWriter | throw (IO.userError "unexpected chord result bus")
  let windowChildren : FixedLookup.Children C
    | true => addChild
    | false => chordChild
  let some fixedWindows := FixedLookup.windowPlacement? fixedBatch windowChildren
      ports fixedUses
    | throw (IO.userError "incorrect fixed-window argument, return, or child placement")
  let windowFields : FixedLookup.Fields C
    | true => sw
    | false => mw
  let fieldIndices : Bool → RecoveryBlake2.PortIndex := fun _ => ports
  let some products := FixedLookup.fieldPlacement? fixedWindows windowFields fieldIndices tuned (calls++chordCalls)
    | throw (IO.userError "incorrect fixed-window field operand or physical return")
  let network : PointFrame.AdditionNetwork C := ⟨groups,addresses,_,placement.down⟩
  let some points := FixedLookup.PrivateChildren.load? topMembers windowFields ports privateUses place.down
    | throw (IO.userError "missing private curve-check products or square ports")
  let some sums := VariableBase.GLV.sums? glv network
    | throw (IO.userError "incorrect placement or returns for the GLV additions")
  let some args := (if h : sums.checkArgs then some (PLift.up h) else none)
    | throw (IO.userError "incorrect GLV addition operands")
  let some loops := VariableBase.GLV.loops? glv mw place.down
    | throw (IO.userError "incorrect double-add schedules, embedded squares or physical GLV loop wiring")
  let some factors := VariableBase.GLV.Products.load? glv windowFields place.down
    | throw (IO.userError "incorrect field invocations in the GLV table or correction")
  IO.println "Certified all four fixed-base parent frame programs for every 255-bit scalar."
  IO.println s!"Certified {fixedCount} fixed-base scalar multiplications across all four Orchard bases ({4*FixedLookup.count width} windows)."
  IO.println s!"Certified the {blindings.size} complete curve sums for viewing keys, note commitments and nullifiers."
  let some (rhoGate,rhoSum) := Canonical.locate g.input.body g.pins.rho RecoveryJoinSplit.baseModulus
    | throw (IO.userError "missing Pallas range check on the input note rho")
  unless Canonical.check g.input.body rhoGate g.pins.rho rhoSum RecoveryJoinSplit.baseModulus do
    throw (IO.userError "invalid Pallas range check on the input note rho")
  IO.println "Checked the input rho canonical field encoding."

  -- Match the root publication, amounts and signed net to the actual caller.
  let rootLinks : Copies := fun a b => ports [a,b]
  let flowCheck : Option (PLift (verifyRootFlows C rootLinks g = true)) :=
    if h : verifyRootFlows C rootLinks g then some ⟨h⟩ else none
  let some flows := flowCheck
    | throw (IO.userError "incorrect root copy lanes")
  unless checkBalancePadding g.balance.body && 320≤64*g.balance.body.usedWords do
    throw (IO.userError "invalid packed balance-frame private span or padding gates")
  let some hash := PoseidonProof.groupByName C Blake3.compressName
    | throw (IO.userError "missing Recovery tree compression group")
  let constants := ix.constants
  let some root := TransferProof.verifyRoot members hash rootLinks flows.down constants
      ports
    | throw (IO.userError "incorrect root publication, balance or 32-level membership path")
  unless g.balance.invocations == 1 && g.input.invocations == 2 && g.output.invocations == 2 &&
      g.keys.invocations == 1 && g.path.invocations == 2 && g.root.invocations == 1 &&
      C.publicWords == 26 do throw (IO.userError "unexpected Recovery frame counts or public prefix")
  IO.println "Certified the root publication, integer balance, and both 32-level paths."

  -- Check the personalized PRF and both field reductions before deriving keys.
  let some blake2 := getGroup (Blake2.compressName 64) | throw (IO.userError "missing BLAKE2b group")
  let some b2def := l.defs.find? (fun (d : ChipDef) => d.body.name == Blake2.compressName 64)
    | throw (IO.userError "missing BLAKE2b frame definition")
  unless blake2.invocations == 16 && RecoveryBlake2.check { b2def with body := blake2.body } &&
      RecoveryBlake2.padding blake2.body do
    throw (IO.userError "incorrect BLAKE2b compression frame")
  let some sites := RecoveryBlake2.ExportCheck.calls C l.defs { b2def with body := blake2.body } blake2
    | throw (IO.userError "unexpected key or note ExpandSeed frame groups")
  for (name,p) in [("jsToBase",RecoveryJoinSplit.baseModulus),("jsToScalar",RecoveryJoinSplit.scalarModulus)] do
    let some d := l.defs.find? (fun d => d.body.name == name) | throw (IO.userError s!"missing {name} definition")
    let some group := getGroup name | throw (IO.userError s!"missing {name} group")
    unless Reduction.check { d with body := group.body } p do throw (IO.userError s!"incorrect Euclidean reducer {name}")
  for (call,reducer) in sites do
    unless call.first+call.lastIndex < blake2.invocations && call.checkCalls C ports && reducer.check call C ports &&
        reducer.invocation < reducer.group.invocations && Reduction.resultCheck reducer C ports do
      throw (IO.userError s!"incorrect ExpandSeed composition at the compression starting at {call.first}")
  IO.println "Checked both Euclidean reducers and bound all 12 personalized ExpandSeed results to their callers."
  IO.println "Checked all 12 BLAKE2b rounds and all 512 output bits for the 16 key and note compressions."
  let some comp := PrfExport.register C l.defs (Blake2.compressName 64) RecoveryBlake2.check
    | throw (IO.userError "missing certified note compression")
  let some baseRed := PrfExport.register C l.defs "jsToBase" (fun d => Reduction.check d RecoveryJoinSplit.baseModulus)
    | throw (IO.userError "missing certified note field reducer")
  let some scalarRed := PrfExport.register C l.defs "jsToScalar" (fun d => Reduction.check d RecoveryJoinSplit.scalarModulus)
    | throw (IO.userError "missing certified note scalar reducer")
  let some auth := spendProduct | throw (IO.userError "missing authorization point product")
  let kg : PoseidonProof.GroupMember C := ⟨g.keys,topMembers.keyMember⟩
  let keyHash := batch.asHash (wiring.down .key)
  let keyBlind := fun pin => blindings.find? (fun b => b.group.body.name == "jsKeys" && b.cm == pin)
  let some ext := keyBlind g.pins.externalIvk | throw (IO.userError "missing external viewing-key blinding")
  let some intKey := keyBlind g.pins.internalIvk | throw (IO.userError "missing internal viewing-key blinding")
  let some keyResult := KeyDerivation.verify g kg auth keyHash ext intKey comp baseRed scalarRed ports sites
    | throw (IO.userError "spending-key derivation does not match the compiled key frame")
  IO.println "Certified the valid Orchard keys derived from the private spending key, including nk and both returned viewing keys."

  -- Finish both branches and connect the membership paths to the root.
  let mut outputProofs : Array (TransferProof.AtSide (fun j => NoteInput.OutputResult C g.output j.val g.pins.outputCmx g.pins.outputAmount)) := #[]
  let mut inputProofs : Array (TransferProof.AtSide (NoteInput.RootInputResult C g)) := #[]
  let some noteDef := l.defs.find? (fun d => d.body.name == "jsNote") | throw (IO.userError "missing note definition")
  for i in [:4] do
    let some q := PositionalPorts.TransferHash.all.find? (fun q => q != .key && q.index == i)
      | throw (IO.userError "missing note hash invocation")
    let hash := batch.asHash (wiring.down q)
    let some blind := blindings.find? (fun b => b.group.body.name == "jsNote" && b.inv == i)
      | throw (IO.userError "missing note blinding proof")
    let some short := sites[4+2*i]? | throw (IO.userError "missing note psi derivation")
    let some long := sites[5+2*i]? | throw (IO.userError "missing note rcm derivation")
    let some note := NoteInput.verifyNote hash blind noteDef comp baseRed scalarRed ports short long
      | throw (IO.userError s!"incorrect note commitment, psi or return encoding for invocation {i}")
    if i % 2 == 1 then
      let some source := outputSources.find? (fun a => a.frame.index == i)
        | throw (IO.userError "missing output note operand proof")
      let some side := (List.finRange 2).find? (fun j => 2*j.val+1 == i)
        | throw (IO.userError "unknown output side")
      let some proof := NoteInput.verifyRootOutput source note ports g side
        | throw (IO.userError s!"incorrect output commitment or value for side {side}")
      outputProofs := outputProofs.push ⟨side,proof.down⟩
    else
      let some side := (List.finRange 2).find? (fun j => 2*j.val == i)
        | throw (IO.userError "unknown input side")
      let some source := inputSources.find? (fun a => a.frame.index == i)
        | throw (IO.userError "missing input note operands")
      let some scalar := nfScalars.find? (fun m => m.site.side == side.val)
        | throw (IO.userError "missing nullifier scalar proof")
      let some nf := blindings.find? (fun b => b.group.body.name == "jsInput" && b.inv == side.val)
        | throw (IO.userError "missing nullifier point addition")
      let some proof := NoteInput.verifyRootInput g side source note ports
          scalar nf flows.down keyResult.down
        | throw (IO.userError s!"incorrect input commitment or nullifier wiring for side {side}")
      let some mul := variableProofs.findSome? (fun v => v.forCaller source)
        | throw (IO.userError "missing variable-base contract for the actual input recipient")
      inputProofs := inputProofs.push ⟨side,proof.down mul.down⟩
  IO.println "Certified both openInput results from the private note openings and derived keys."
  IO.println "Certified all 765 return bits of each of the four note invocations against the Orchard openNote specification."
  IO.println "Certified both decoded output notes against the published commitments, with the corresponding public nullifiers as rho."
  let some old := TransferProof.both inputProofs | throw (IO.userError "missing input certificate")
  let some fresh := TransferProof.both outputProofs | throw (IO.userError "missing output certificate")
  let some treeDef := l.defs.find? (fun d => d.body.name == Blake3.compressName)
    | throw (IO.userError "missing tree compression definition")
  let some keyDef := l.defs.find? (fun d => d.body.name == "jsKeys")
    | throw (IO.userError "missing key definition")
  let some cm := resultStart l.defs "jsNote" 0 510
    | throw (IO.userError "missing note commitment coordinates")
  let prf : TransferPrf.Groups C :=
    ⟨comp.group,baseRed.group,scalarRed.group,comp.defn,baseRed.defn,scalarRed.defn⟩
  let fixed : FixedBases C ports := ⟨params,paramCert,fixedBatch,windowChildren,fixedWindows,windowFields,products⟩
  let some recipient := (if h : glv.checkRecipient g ports then some (PLift.up h) else none)
    | throw (IO.userError "incorrect GLV input or diversified public key return")
  let some finalAdds := Blinding.load? sums.net g noteMember.group cm blindingUses
    | throw (IO.userError "missing or overlapping final blinding additions")
  let some cached := Blinding.squares? topMembers noteMember cm (windowFields true) ports blindingUses
    | throw (IO.userError "missing or overlapping cached squares for final additions")
  let children : ChildPlan topMembers noteMember cm ports :=
    ⟨fixed,points,cached,glv,⟨sums,loops,factors⟩,finalAdds,args.down,recipient.down,nullifiers⟩
  let opening ← buildOpening topMembers root.val hash noteMember treeDef noteDef keyDef cm prf ix place.down children batch wiring.down
  IO.println "Certified the transaction, key, note, balance, path, expansion, curve, Sinsemilla and Poseidon batches on one packed witness."
  return ⟨⟨place.down,g,root.val,keyResult.down,old.down,fresh.down⟩,opening.down⟩
