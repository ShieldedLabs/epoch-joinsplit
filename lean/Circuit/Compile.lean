import Circuit.Builder

/-!
# Call-Graph Flattener, Aligned `ChipGroup` Layout & 64-Bit `Port` Packer
-/

namespace Ironwood.R1CS.Circuit

private def BitRef.lt (a b : BitRef) : Bool :=
  a.word < b.word || (a.word == b.word && a.bit < b.bit)

structure CopyEq where
  refs     : Array BitRef
  constBit : Bool
  deriving Inhabited, DecidableEq, Repr

namespace CopyEq

def zero : CopyEq := { refs := #[], constBit := false }

def ofBitRef (r : BitRef) : CopyEq :=
  if r.word == 0 && r.bit == 0 then { refs := #[], constBit := true }
  else { refs := #[r], constBit := false }

def xor (a b : CopyEq) : CopyEq := Id.run do
  let mut out : Array BitRef := Array.mkEmpty (a.refs.size + b.refs.size)
  let mut i := 0
  let mut j := 0
  while i < a.refs.size && j < b.refs.size do
    let x := a.refs[i]!
    let y := b.refs[j]!
    if x == y then
      i := i + 1; j := j + 1
    else if BitRef.lt x y then
      out := out.push x; i := i + 1
    else
      out := out.push y; j := j + 1
  while i < a.refs.size do out := out.push a.refs[i]!; i := i + 1
  while j < b.refs.size do out := out.push b.refs[j]!; j := j + 1
  return { refs := out, constBit := a.constBit ^^ b.constBit }

def isEmpty (e : CopyEq) : Bool :=
  e.refs.isEmpty && !e.constBit

def lt (a b : CopyEq) : Bool := Id.run do
  if a.refs.size != b.refs.size then return a.refs.size < b.refs.size
  for i in [:a.refs.size] do
    if a.refs[i]! != b.refs[i]! then return BitRef.lt a.refs[i]! b.refs[i]!
  return (!a.constBit && b.constBit)

end CopyEq

structure InvNode where
  chipIdx    : Nat
  invIdx     : Nat
  childNodes : Array Nat
  deriving Repr, Inhabited

structure CircuitLayout where
  defs         : Array ChipDef
  groupOfChip  : Array (Option Nat)
  chipOfGroup  : Array Nat
  nodes        : Array InvNode
  circuit      : ChipCircuit
  wholePorts   : Nat
  runPorts     : Nat
  scalarCopyEq : Nat
  deriving Repr, Inhabited

namespace Compile

private structure EnumState where
  defs   : Array ChipDef
  counts : Array Nat
  nodes  : Array InvNode := #[]

private partial def enumTree (chipIdx : Nat) : StateM EnumState Nat := do
  let st ← get
  let invIdx := st.counts[chipIdx]!
  let nodeIdx := st.nodes.size
  let chip := st.defs[chipIdx]!
  set { st with
    counts := st.counts.set! chipIdx (invIdx + 1)
    nodes  := st.nodes.push { chipIdx, invIdx, childNodes := #[] } }
  let mut children : Array Nat := Array.mkEmpty chip.calls.size
  for site in chip.calls do
    let some calleeIdx := st.defs.findIdx? (fun d => d.body.name == site.callee)
      | panic! s!"unknown callee chip {site.callee}"
    let childNode ← enumTree calleeIdx
    children := children.push childNode
  modify fun s =>
    { s with nodes := s.nodes.set! nodeIdx { s.nodes[nodeIdx]! with childNodes := children } }
  return nodeIdx

private def resolveForm (g : ChipGroup) (invIdx : Nat) (f : Form) : CopyEq :=
  f.foldl (fun acc p => CopyEq.xor acc (CopyEq.ofBitRef (g.pinRef invIdx p))) CopyEq.zero

private def asWholeWordPort? (eqs : Array CopyEq) (start : Nat) : Option Port := Id.run do
  if start + 64 > eqs.size then return none
  let first := eqs[start]!
  if first.refs.any (fun r => r.bit != 0) then return none
  let words := first.refs.map (·.word)
  if words.isEmpty && !(List.range 64).any (fun k => eqs[start + k]!.constBit) then
    return none
  for k in [1:64] do
    let ek := eqs[start + k]!
    if ek.refs.size != words.size then return none
    for m in [:words.size] do
      let r := ek.refs[m]!
      if r.word != words[m]! || r.bit != k then return none
  let mask := pack64 fun k => eqs[start + k.val]!.constBit
  return some { words, runs := #[], constMask := mask }

private structure SliceBundle where
  len        : Nat
  termStarts : Array (Nat × Nat)
  constBits  : Array Bool

private def canExtendBundle (cur : CopyEq) (step : Nat) (starts : Array (Nat × Nat)) : Bool :=
  Id.run do
    if cur.refs.size != starts.size then return false
    for m in [:starts.size] do
      let (w0, b0) := starts[m]!
      let r := cur.refs[m]!
      if r.word != w0 || r.bit != b0 + step || b0 + step >= 64 then return false
    return true

/-- Deduplicate identical non-whole-word scalar equations while preserving contiguous bit runs. -/
private def dedupLeftover (xs : Array CopyEq) : Array CopyEq := Id.run do
  if xs.isEmpty then return #[]
  -- Sort by `(refs.map (word, bit - refs[0].bit), refs[0].bit)`? Keeping original emission order
  -- already keeps contiguous bit runs adjacent; just drop exact adjacent duplicates if any.
  let mut out : Array CopyEq := Array.mkEmpty xs.size
  for e in xs do
    if out.back? != some e then
      out := out.push e
  return out

private def packPorts (rawEqs : Array CopyEq) : Array Port × Nat × Nat := Id.run do
  let eqs := rawEqs.filter (!·.isEmpty)
  let mut wholePorts : Array Port := #[]
  let mut leftover : Array CopyEq := #[]
  let mut i := 0
  while i < eqs.size do
    match asWholeWordPort? eqs i with
    | some port =>
      wholePorts := wholePorts.push port
      i := i + 64
    | none =>
      leftover := leftover.push eqs[i]!
      i := i + 1

  let cleanLeftover := dedupLeftover leftover
  let mut bundles : Array SliceBundle := #[]
  let mut j := 0
  while j < cleanLeftover.size do
    let first := cleanLeftover[j]!
    let starts := first.refs.map fun r => (r.word, r.bit)
    let mut consts : Array Bool := #[first.constBit]
    let mut len := 1
    while len < 64 && j + len < cleanLeftover.size &&
          canExtendBundle cleanLeftover[j + len]! len starts do
      consts := consts.push cleanLeftover[j + len]!.constBit
      len := len + 1
    bundles := bundles.push { len, termStarts := starts, constBits := consts }
    j := j + len

  let sortedBundles := bundles.toList.mergeSort (fun a b => a.len > b.len) |>.toArray
  let mut openRuns : Array (Nat × Array BitRun × Array Bool) := #[]
  for b in sortedBundles do
    let mut placed := false
    for pIdx in [:openRuns.size] do
      let (used, runs, cbits) := openRuns[pIdx]!
      if !placed && used + b.len <= 64 then
        let newRuns := b.termStarts.foldl (fun acc (w, sb) =>
          acc.push { word := w, srcBit := sb, dstLane := used, len := b.len }) runs
        openRuns := openRuns.set! pIdx (used + b.len, newRuns, cbits ++ b.constBits)
        placed := true
    if !placed then
      let newRuns := b.termStarts.map fun (w, sb) =>
        { word := w, srcBit := sb, dstLane := 0, len := b.len : BitRun }
      openRuns := openRuns.push (b.len, newRuns, b.constBits)

  let runPorts : Array Port := openRuns.map fun (_, runs, cbits) =>
    let mask := pack64 fun k => cbits[k.val]?.getD false
    { words := #[], runs, constMask := mask }

  return (wholePorts ++ runPorts, wholePorts.size, runPorts.size)

/-- Large standalone workloads may pack bounded batches, preserving every scalar
binding while limiting temporary memory. Keep whole-word ports first in the export. -/
private structure PortBatches where
  whole : Array Port := #[]
  runs : Array Port := #[]
  equations : Nat := 0

private def PortBatches.flush (b : PortBatches) (eqs : Array CopyEq) : PortBatches := Id.run do
  let (packed, n, _) := packPorts eqs
  return { whole := b.whole ++ packed.extract 0 n, runs := b.runs ++ packed.extract n packed.size,
           equations := b.equations + (eqs.filter (!·.isEmpty)).size }

/-- Place the frame invocations and bind the root inputs to the supplied public bit positions.
Notice **back-to-front / tight stride packing**: ordering active groups by **increasing** `wordStride`
(after `publicWords`) avoids rounding `publicWords = 26` up to `1024` before small chips, saving up
to `~1,000` wasted alignment words (`8 KiB`) right at the start of the witness! -/
def layout (defs : Array ChipDef) (pubWords : Nat) (publicPins : Array BitRef) (batchPorts := false) : CircuitLayout := Id.run do
  let (_, st) := (enumTree 0).run { defs, counts := Array.replicate defs.size 0 }

  let activeIndices := (Array.range defs.size).filter fun idx => st.counts[idx]! > 0
  -- Sort by increasing `wordStride` so small-stride chips fill the low gap `[pubWords .. nextPow2)`
  -- before large-stride chips (`blake3Compress` at stride `256`)!
  let ordered := activeIndices.toList.mergeSort (fun i j =>
    let bi := defs[i]!.body
    let bj := defs[j]!.body
    bi.wordStride < bj.wordStride ||
      (bi.wordStride == bj.wordStride && bi.packets < bj.packets)) |>.toArray

  let mut wordCursor := pubWords
  let mut pktCursor := 0
  let mut groups : Array ChipGroup := Array.mkEmpty ordered.size
  let mut chipOfGroup : Array Nat := Array.mkEmpty ordered.size
  let mut groupOfChip : Array (Option Nat) := Array.replicate defs.size none

  for chipIdx in ordered do
    let body := defs[chipIdx]!.body
    let invs := st.counts[chipIdx]!
    let stride := body.wordStride
    wordCursor := (wordCursor + stride - 1) / stride * stride
    let pkts := body.packets
    pktCursor := (pktCursor + pkts - 1) / pkts * pkts
    let gIdx := groups.size
    groups := groups.push {
      body
      invocations := invs
      wordBase    := wordCursor
      packetBase  := pktCursor
    }
    chipOfGroup := chipOfGroup.push chipIdx
    groupOfChip := groupOfChip.set! chipIdx (some gIdx)
    wordCursor := wordCursor + invs * stride
    pktCursor  := pktCursor + invs * pkts

  let mut copyEqs : Array CopyEq := #[]
  let mut batches : PortBatches := {}
  let rootGroup := groups[groupOfChip[0]!.get!]!

  -- 1. Public input bindings:
  for i in [:publicPins.size] do
    copyEqs := copyEqs.push (CopyEq.xor
      (CopyEq.ofBitRef (rootGroup.pinRef 0 (i + 1))) (CopyEq.ofBitRef publicPins[i]!))

  -- 2. CallSite bindings:
  for node in st.nodes do
    let callerDef := defs[node.chipIdx]!
    let callerGrp := groups[groupOfChip[node.chipIdx]!.get!]!
    for siteIdx in [:callerDef.calls.size] do
      let site := callerDef.calls[siteIdx]!
      let calleeNode := st.nodes[node.childNodes[siteIdx]!]!
      let calleeDef := defs[calleeNode.chipIdx]!
      let calleeGrp := groups[groupOfChip[calleeNode.chipIdx]!.get!]!

      for j in [:calleeDef.inputBits] do
        let calleeInEq := CopyEq.ofBitRef (calleeGrp.pinRef calleeNode.invIdx (j + 1))
        match site.args[j]! with
        | .priv _ _ => pure ()
        | .bound f =>
          let callerEq := resolveForm callerGrp node.invIdx f
          copyEqs := copyEqs.push (CopyEq.xor calleeInEq callerEq)
        | .childOut prevSite outBit =>
          let prevNode := st.nodes[node.childNodes[prevSite]!]!
          let prevDef := defs[prevNode.chipIdx]!
          let prevGrp := groups[groupOfChip[prevNode.chipIdx]!.get!]!
          let prevOutEq := resolveForm prevGrp prevNode.invIdx prevDef.output[outBit]!
          copyEqs := copyEqs.push (CopyEq.xor calleeInEq prevOutEq)

      if site.retPin > 0 then
        for j in [:site.retBits] do
          let callerRetEq := CopyEq.ofBitRef (callerGrp.pinRef node.invIdx (site.retPin + j))
          let calleeOutEq := resolveForm calleeGrp calleeNode.invIdx calleeDef.output[j]!
          copyEqs := copyEqs.push (CopyEq.xor callerRetEq calleeOutEq)
      if !site.expected.isEmpty then
        for j in [:site.expected.size] do
          let callerExpEq := resolveForm callerGrp node.invIdx site.expected[j]!
          let calleeOutEq := resolveForm calleeGrp calleeNode.invIdx calleeDef.output[j]!
          copyEqs := copyEqs.push (CopyEq.xor callerExpEq calleeOutEq)

      if batchPorts && copyEqs.size >= 2048 then
        batches := batches.flush copyEqs
        copyEqs := #[]

  batches := batches.flush copyEqs
  let scalarCopyEq := batches.equations
  let (wholePorts, runPorts) := (batches.whole.size, batches.runs.size)
  let ports := batches.whole ++ batches.runs
  let wordLog   := BodyBuilder.ceilLog2 (max 1 wordCursor)
  let packetLog := BodyBuilder.ceilLog2 (max 1 pktCursor)
  let portLog   := BodyBuilder.ceilLog2 (max 1 ports.size)

  return {
    defs
    groupOfChip
    chipOfGroup
    nodes := st.nodes
    circuit := {
      publicWords := pubWords
      wordLog
      packetLog
      portLog
      groups
      ports
    }
    wholePorts
    runPorts
    scalarCopyEq
  }

/-- Standalone arithmetic relation. Word zero supplies the affine unit. -/
def kernel (defs : Array ChipDef) (batchPorts := false) : CircuitLayout :=
  let n := defs[0]!.inputBits
  let pins := (Array.range n).map fun i => { word := 1 + i / 64, bit := i % 64 : BitRef }
  layout defs (1 + (n + 63) / 64) pins batchPorts

end Compile

end Ironwood.R1CS.Circuit
