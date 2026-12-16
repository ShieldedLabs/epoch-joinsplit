import Circuit.Compile

/-! IWK1 binary encoding of a standalone circuit layout. -/

namespace Ironwood.R1CS.Circuit.Export

private abbrev BufM := StateM ByteArray

private def putU8 (v : Nat) : BufM Unit := modify fun b => b.push v.toUInt8

private def putU32 (v : Nat) : BufM Unit := modify fun b =>
  b |>.push (v &&& 0xFF).toUInt8
    |>.push ((v >>> 8) &&& 0xFF).toUInt8
    |>.push ((v >>> 16) &&& 0xFF).toUInt8
    |>.push ((v >>> 24) &&& 0xFF).toUInt8

private def putU64 (v : Nat) : BufM Unit := do
  putU32 (v &&& 0xFFFF_FFFF)
  putU32 (v >>> 32)

private def putBytes (bs : ByteArray) : BufM Unit := do
  putU32 bs.size
  modify fun b => b ++ bs

private def putStr (s : String) : BufM Unit :=
  putBytes s.toUTF8

private def putU32Array (xs : Array Nat) : BufM Unit := do
  putU32 xs.size
  for x in xs do putU32 x

private def putForm (f : Form) : BufM Unit :=
  putU32Array f

private def putBus (bus : Bus) : BufM Unit := do
  putU32 bus.size
  for f in bus do putForm f

private def putCSR (m : CSR) : BufM Unit := do
  putU32Array m.offsets
  putU32Array m.columns

private inductive ArgSpan where
  | zero     (len : Nat)
  | one      (len : Nat)
  | pins     (startPin len : Nat)
  | priv     (slot startBit len : Nat)
  | childOut (callIdx startBit len : Nat)
  | form     (f : Form)

private def compressArgSpans (args : ArgBus) : Array ArgSpan := Id.run do
  let mut spans : Array ArgSpan := #[]
  let mut i := 0
  while i < args.size do
    match args[i]! with
    | .bound #[] =>
      let mut len := 1
      while i + len < args.size && args[i + len]! == .bound #[] do len := len + 1
      spans := spans.push (.zero len)
      i := i + len
    | .bound #[0] =>
      let mut len := 1
      while i + len < args.size && args[i + len]! == .bound #[0] do len := len + 1
      spans := spans.push (.one len)
      i := i + len
    | .bound #[p] =>
      let mut len := 1
      while i + len < args.size && args[i + len]! == .bound #[p + len] do len := len + 1
      spans := spans.push (.pins p len)
      i := i + len
    | .priv s b0 =>
      let mut len := 1
      while i + len < args.size && args[i + len]! == .priv s (b0 + len) do len := len + 1
      spans := spans.push (.priv s b0 len)
      i := i + len
    | .childOut c b0 =>
      let mut len := 1
      while i + len < args.size && args[i + len]! == .childOut c (b0 + len) do len := len + 1
      spans := spans.push (.childOut c b0 len)
      i := i + len
    | .bound f =>
      spans := spans.push (.form f)
      i := i + 1
  return spans

private def putArgSpan (sp : ArgSpan) : BufM Unit :=
  match sp with
  | .zero len => do putU8 0; putU32 len
  | .one len => do putU8 1; putU32 len
  | .pins p len => do putU8 2; putU32 p; putU32 len
  | .priv s b0 len => do putU8 3; putU32 s; putU32 b0; putU32 len
  | .childOut c b0 len => do putU8 4; putU32 c; putU32 b0; putU32 len
  | .form f => do putU8 5; putForm f

private def putStep (s : Step) : BufM Unit :=
  match s with
  | .priv outPin bits => do
    putU8 0
    putU32 outPin
    putU32 bits
    putU8 0 -- Raw private bits
  | .product outPin a b => do
    putU8 1
    putU32 outPin
    putForm a
    putForm b
  | .mux outPin dir x y => do
    putU8 2
    putU32 outPin
    putForm dir
    putBus x
    putBus y
  | .affine outPin vals => do
    putU8 3
    putU32 outPin
    putBus vals
  | .addMasked outPin x y mask => do
    putU8 4
    putU32 outPin
    putBus x
    putBus y
    putBus mask
  | .divRemConst quotPin remPin width modulus x => do
    putU8 10
    putU32 quotPin
    putU32 remPin
    putU32 width
    putU32Array ((Array.range ((width + 31) / 32)).map fun i => (modulus >>> (32*i)) % (2^32))
    putBus x
  | .productDivRem qp rp w p x y => do
    putU8 12
    putU32 qp
    putU32 rp
    putU32 w
    putU32Array ((Array.range ((w+31)/32)).map fun i => (p >>> (32*i)) % (2^32))
    putBus x
    putBus y
  | .linearDivRem qp rp w p coeffs xs => do
    let limbs := fun (n : Nat) => (Array.range ((w+31)/32)).map fun i => (n >>> (32*i)) % (2^32)
    putU8 17
    putU32 qp
    putU32 rp
    putU32 w
    putU32Array (limbs p)
    putU32 coeffs.size
    for i in [:coeffs.size] do
      putU32Array (limbs coeffs[i]!)
      putBus xs[i]!
  | .productLinearDivRem qp rp w p a b coeffs xs => do
    let limbs := fun (n : Nat) => (Array.range ((w+31)/32)).map fun i => (n >>> (32*i)) % (2^32)
    putU8 20
    putU32 qp
    putU32 rp
    putU32 w
    putU32Array (limbs p)
    putBus a
    putBus b
    putU32 coeffs.size
    for i in [:coeffs.size] do
      putU32Array (limbs coeffs[i]!)
      putBus xs[i]!
  | .lateBegin => putU8 18
  | .lateEnd => putU8 19
  | .mersenneFold dest src n k => do
    putU8 13
    putU32 dest
    putU32 src
    putU32 n
    putU32 k
  | .fieldQuotient outPin width modulus x y => do
    putU8 11
    putU32 outPin
    putU32 width
    putU32Array ((Array.range ((width + 31) / 32)).map fun i => (modulus >>> (32*i)) % (2^32))
    putBus x
    putBus y
  | .babaiSplit outPin halfDigits modulus a b c k => do
    putU8 14
    putU32 outPin
    putU32 halfDigits
    for n in #[modulus, a, b, c] do
      putU32Array ((Array.range 9).map fun i => (n >>> (32*i)) % (2^32))
    putBus k
  | .scalarSplit outPin digits modulus a b k => do
    putU8 15
    putU32 outPin
    putU32 digits
    for n in #[modulus, a, b] do
      putU32Array ((Array.range 9).map fun i => (n >>> (32*i)) % (2^32))
    putBus k
  | .pointMul outPin width modulus k p => do
    putU8 16
    putU32 outPin
    putU32 width
    putU32Array ((Array.range ((width + 31) / 32)).map fun i => (modulus >>> (32*i)) % (2^32))
    putBus k
    putBus p
  | .subExact outPin x y => do
    putU8 5
    putU32 outPin
    putBus x
    putBus y
  | .writeIf dstPin guard vals => do
    putU8 8
    putU32 dstPin
    putForm guard
    putBus vals
  | .call siteIdx => do
    putU8 9
    putU32 siteIdx

private def encodeLayout (c : CircuitLayout) (header : BufM Unit) : ByteArray :=
  let (_, bytes) := (do
    header
    putU32 c.circuit.publicWords
    putU32 c.circuit.wordLog
    putU32 c.circuit.packetLog
    putU32 c.circuit.portLog
    putU32 c.wholePorts
    putU32 c.runPorts
    putU32 c.scalarCopyEq

    -- ChipDefs
    putU32 c.defs.size
    for d in c.defs do
      putStr d.body.name
      putU32 d.body.usedWords
      putU32 d.body.wordStrideLog
      putU32 d.body.packetLog
      putU32 d.inputBits
      putU32 d.localBits
      putU32 d.privSlots
      putCSR d.body.localA
      putCSR d.body.localB
      putCSR d.body.localC
      putBus d.output
      putU32 d.calls.size
      for site in d.calls do
        let calleeIdx := (c.defs.findIdx? (fun (cd : ChipDef) => cd.body.name == site.callee)).getD 0
        putU32 calleeIdx
        putU32 site.retPin
        putU32 site.retBits
        let spans := compressArgSpans site.args
        putU32 spans.size
        for sp in spans do putArgSpan sp
        putBus site.expected
      putU32 d.steps.size
      for st in d.steps do putStep st

    -- Group mapping & ChipGroups
    putU32 c.groupOfChip.size
    for gOpt in c.groupOfChip do
      putU32 (gOpt.getD 0xFFFF_FFFF)

    putU32 c.circuit.groups.size
    for idx in [:c.circuit.groups.size] do
      let g := c.circuit.groups[idx]!
      putU32 c.chipOfGroup[idx]!
      putU32 g.invocations
      putU32 g.wordBase
      putU32 g.packetBase

    -- Flattened call-tree nodes
    putU32 c.nodes.size
    for node in c.nodes do
      putU32 node.chipIdx
      putU32 node.invIdx
      putU32Array node.childNodes

    -- Copy Ports
    putU32 c.circuit.ports.size
    for port in c.circuit.ports do
      putU64 port.constMask.toNat
      putU32Array port.words
      putU32 port.runs.size
      for r in port.runs do
        putU32 r.word
        putU8 r.srcBit
        putU8 r.dstLane
        putU8 r.len
        putU8 0
  ).run (ByteArray.emptyWithCapacity (512 * 1024))
  bytes

def encodeKernel (c : CircuitLayout) : ByteArray := encodeLayout c do
  modify fun b => b ++ "IWK1".toUTF8

end Ironwood.R1CS.Circuit.Export
