import Model

/-!
# Minimal Word-Aligned Circuit Builder DSL

1. **Canonical GF(2) `Form`s:** Sorted pin arrays (`0` = global unit `1`, `q + 1` = local bit `q`).
2. **Word-Aligned Local Pins:** `align64` places ≥64-bit buses on `0 mod 64` local bit boundaries
   at construction time.
3. **Pass-Through Private Elision (`Arg.priv`) & Direct Forwarding (`Arg.childOut`):**
   Eliminates duplicate caller storage and intermediate relay copies.
-/

namespace Ironwood.R1CS.Circuit

/-- Sorted, strictly increasing local pin indices (`0` = constant `1`; `q + 1` = local bit `q`). -/
abbrev Form := Array Nat

/-- Multi-bit bus (LSB first: index `0` is bit `0`). -/
abbrev Bus := Array Form

namespace Form

def zero : Form := #[]
def one  : Form := #[0]
def pin  (p : Nat) : Form := #[p]

/-- Symmetric difference of two sorted pin lists (GF(2) XOR). -/
def xor (a b : Form) : Form := Id.run do
  let mut out : Array Nat := Array.mkEmpty (a.size + b.size)
  let mut i := 0
  let mut j := 0
  while i < a.size && j < b.size do
    let x := a[i]!
    let y := b[j]!
    if x == y then
      i := i + 1; j := j + 1
    else if x < y then
      out := out.push x; i := i + 1
    else
      out := out.push y; j := j + 1
  while i < a.size do out := out.push a[i]!; i := i + 1
  while j < b.size do out := out.push b[j]!; j := j + 1
  return out

def inv (a : Form) : Form := xor a one

end Form

namespace Bus

def const (val width : Nat) : Bus :=
  Array.ofFn fun (i : Fin width) =>
    if (val >>> i.val) &&& 1 == 1 then Form.one else Form.zero

def constBytes (bs : Array UInt8) : Bus := Id.run do
  let mut out : Bus := Array.mkEmpty (8 * bs.size)
  for b in bs do
    for k in [:8] do
      out := out.push (if (b.toNat >>> k) &&& 1 == 1 then Form.one else Form.zero)
  return out

def xor (x y : Bus) : Bus :=
  Array.ofFn fun (i : Fin x.size) => Form.xor x[i] (y[i.val]?.getD Form.zero)

def inv (x : Bus) : Bus :=
  x.map Form.inv

def extend (x : Bus) (width : Nat) : Bus :=
  Array.ofFn fun (i : Fin width) => x[i.val]?.getD Form.zero

def signExtend (x : Bus) (width : Nat) : Bus :=
  let sign := x.back?.getD Form.zero
  Array.ofFn fun (i : Fin width) => x[i.val]?.getD sign

/-- 32/64-bit integer right rotation in LSB-first bit order: `out[i] = x[(i + r) % w]`. -/
def rotR (x : Bus) (r : Nat) : Bus :=
  if x.isEmpty then #[]
  else Array.ofFn fun (i : Fin x.size) => x[(i.val + r) % x.size]!

def slice (x : Bus) (start len : Nat) : Bus :=
  x.extract start (start + len)

end Bus

/-- Callee input bit source: caller `Form`, free private bit in callee, or earlier child output. -/
inductive Arg where
  | bound    (f : Form)
  | priv     (slot : Nat) (bitIdx : Nat)
  | childOut (callIdx : Nat) (bitIdx : Nat)
  deriving DecidableEq, Repr, Inhabited

abbrev ArgBus := Array Arg

namespace ArgBus

def ofBus (b : Bus) : ArgBus := b.map Arg.bound

def const (val width : Nat) : ArgBus := ofBus (Bus.const val width)

def constBytes (bs : Array UInt8) : ArgBus := ofBus (Bus.constBytes bs)

def priv (slot bits : Nat) : ArgBus :=
  Array.ofFn fun (i : Fin bits) => Arg.priv slot i.val

def padZero (a : ArgBus) (width : Nat) : ArgBus :=
  Array.ofFn fun (i : Fin width) => a[i.val]?.getD (.bound Form.zero)

end ArgBus

/-- Sub-chip invocation recorded inside a `ChipDef`. -/
structure CallSite where
  callee   : String
  args     : ArgBus
  retPin   : Nat := 0
  retBits  : Nat := 0
  expected : Bus := #[]
  deriving Repr, Inhabited

/-- Compact witness-evaluation step exported alongside `ChipCircuit` for `< 8%` non-BLAKE3 glue chips. -/
inductive Step where
  | priv         (outPin bits : Nat)
  | product      (outPin : Nat) (a b : Form)
  | mux          (outPin : Nat) (dir : Form) (x y : Bus)
  | affine       (outPin : Nat) (vals : Bus)
  | addMasked    (outPin : Nat) (x y mask : Bus)
  /-- Arithmetic hints only. The emitting chip constrains the result. A zero remPin skips the remainder. -/
  | divRemConst (quotPin remPin width modulus : Nat) (x : Bus)
  | productDivRem (quotPin remPin width modulus : Nat) (x y : Bus)
  | mersenneFold (outPin inPin inBits k : Nat)
  /-- The steps between `lateBegin` and `lateEnd` read only pins written before
  them or by themselves, and no step outside reads a pin they write. A witness
  writer may run them after the frame's other steps. They do not nest. -/
  | lateBegin
  | lateEnd
  /-- Quotient (`width` bits) and remainder of Σ coeffs[i]·xs[i] by `modulus`. -/
  | linearDivRem (quotPin remPin width modulus : Nat) (coeffs : Array Nat) (xs : Array Bus)
  /-- Quotient (`width` bits) and remainder of a·b + Σ coeffs[i]·xs[i] by `modulus`. -/
  | productLinearDivRem (quotPin remPin width modulus : Nat) (a b : Bus) (coeffs : Array Nat) (xs : Array Bus)
  | fieldQuotient (outPin width modulus : Nat) (x y : Bus)
  /-- Babai rounding of (k,0) in the lattice basis (a,-b),(b,c) of determinant
  `modulus`. Writes E1, e1, E2, e2 with k_i = 2E_i - (4^halfDigits-1) - e_i. -/
  | babaiSplit (outPin halfDigits modulus a b c : Nat) (k : Bus)
  /-- Euclid on (a - bω, k) in Z[ω], where a² + ab + b² = `modulus`. Writes
  (E_i, e_i) for i = 1..4 with w_i = 2E_i - (2^digits-1) - e_i, short, and
  w_1 + λw_2 ≡ k(w_3 + λw_4) for the λ with a ≡ bλ. -/
  | scalarSplit (outPin digits modulus a b : Nat) (k : Bus)
  /-- [k]P on a curve y² = x³ + b over the prime field `modulus`, as x then y.
  P is x then y, `width` bits each. The identity is (0,0). -/
  | pointMul (outPin width modulus : Nat) (k p : Bus)
  | subExact     (outPin : Nat) (x y : Bus)
  | writeIf      (dstPin : Nat) (guard : Form) (vals : Bus)
  | call         (siteIdx : Nat)
  deriving Repr, Inhabited

/-- Complete definition of one reusable chip before global layout. -/
structure ChipDef where
  body      : ChipBody
  inputBits : Nat
  localBits : Nat
  privSlots : Nat
  steps     : Array Step
  calls     : Array CallSite
  output    : Bus
  deriving Repr, Inhabited

/-- Mutable state while constructing a `ChipDef`. -/
structure BodyBuilder where
  name      : String
  inputBits : Nat := 0
  localBits : Nat := 0
  privSlots : Nat := 0
  rowsA     : Array Form := #[]
  rowsB     : Array Form := #[]
  rowsC     : Array Form := #[]
  steps     : Array Step := #[]
  calls     : Array CallSite := #[]
  deriving Inhabited

abbrev BuildM := StateM BodyBuilder

namespace BodyBuilder

def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

def align64 : BuildM Unit := modify fun s =>
  { s with localBits := (s.localBits + 63) / 64 * 64 }

def allocRaw (n : Nat) : BuildM (Nat × Bus) := do
  let s ← get
  let firstPin := s.localBits + 1
  set { s with localBits := s.localBits + n }
  return (firstPin, Array.ofFn fun (i : Fin n) => Form.pin (firstPin + i.val))

def allocAligned (n : Nat) : BuildM (Nat × Bus) := do
  if n >= 64 then align64
  allocRaw n

def inputs (n : Nat) : BuildM Bus := do
  let s ← get
  assert! s.localBits == 0
  let (_, bus) ← allocRaw n
  modify fun s => { s with inputBits := n }
  return bus

/-- Reserve a free private witness `ArgBus` passed directly into a callee input (zero local pins). -/
def freePrivArg (bits : Nat) : BuildM ArgBus := do
  let s ← get
  let slot := s.privSlots
  set { s with privSlots := slot + 1 }
  return ArgBus.priv slot bits

/-- Allocate `bits` local private witness pins read sequentially from the private witness stream. -/
def priv (bits : Nat) (aligned : Bool := bits >= 64) : BuildM Bus := do
  if aligned then align64
  let (pin, bus) ← allocRaw bits
  modify fun s => { s with steps := s.steps.push (.priv pin bits) }
  return bus

def emitGate (a b c : Form) : BuildM Unit := modify fun s =>
  { s with rowsA := s.rowsA.push a, rowsB := s.rowsB.push b, rowsC := s.rowsC.push c }

/-- Pad constraint rows to a `0 mod 64` packet boundary so `≥ 64`-bit `materialize` and `swap`
    buses preserve exact `I_64` whole-word (`bit k == lane k`) and `Broadcast64` packet structure. -/
def alignPacket64 : BuildM Unit := modify fun s => Id.run do
  let rem := s.rowsA.size % 64
  if rem == 0 then return s
  let pad := 64 - rem
  let mut ra := s.rowsA
  let mut rb := s.rowsB
  let mut rc := s.rowsC
  for _ in [:pad] do
    ra := ra.push Form.zero
    rb := rb.push Form.zero
    rc := rc.push Form.zero
  return { s with rowsA := ra, rowsB := rb, rowsC := rc }

def materialize (vals : Bus) (aligned : Bool := vals.size >= 64) : BuildM Bus := do
  if aligned then
    align64
    alignPacket64
  let (pin, out) ← allocRaw vals.size
  modify fun s => { s with steps := s.steps.push (.affine pin vals) }
  for i in [:vals.size] do
    let diff := Form.xor out[i]! vals[i]!
    emitGate Form.one diff Form.zero
  return out

def eqIf (g : Form) (x y : Bus) : BuildM Unit := do
  assert! x.size == y.size
  if g.isEmpty then return
  for i in [:x.size] do
    let diff := Form.xor x[i]! y[i]!
    if !diff.isEmpty then
      emitGate g diff Form.zero

def assertEq (x y : Bus) : BuildM Unit :=
  eqIf Form.one x y

def product (a b : Form) : BuildM Form := do
  if a.isEmpty || b.isEmpty then return Form.zero
  if a == Form.one then return b
  if b == Form.one || a == b then return a
  let (pin, out) ← allocRaw 1
  modify fun s => { s with steps := s.steps.push (.product pin a b) }
  emitGate a b out[0]!
  return out[0]!

def allBits (bits : Bus) : BuildM Form := do
  if bits.isEmpty then return Form.one
  let mut level := bits
  while level.size > 1 do
    let mut next : Bus := #[]
    let mut i := 0
    while i < level.size do
      if i + 1 < level.size then
        let p ← product level[i]! level[i + 1]!
        next := next.push p
        i := i + 2
      else
        next := next.push level[i]!
        i := i + 1
    level := next
  return level[0]!

def anyBit (bits : Bus) : BuildM Form := do
  if bits.isEmpty then return Form.zero
  let invAll ← allBits (Bus.inv bits)
  return Form.inv invAll

def swap (dir : Form) (x y : Bus) (aligned : Bool := x.size >= 64) : BuildM (Bus × Bus) := do
  assert! x.size == y.size
  if aligned then
    align64
    alignPacket64
  let (pin, left) ← allocRaw x.size
  modify fun s => { s with steps := s.steps.push (.mux pin dir x y) }
  let delta := Bus.xor x y
  for i in [:x.size] do
    emitGate dir delta[i]! (Form.xor left[i]! x[i]!)
  let right := Bus.xor delta left
  return (left, right)

def checkAdd (x y sum : Bus) : BuildM Unit := do
  let w := x.size
  assert! w >= 1 && y.size == w && sum.size == w
  let lsb := Form.xor (Form.xor x[0]! y[0]!) sum[0]!
  if !lsb.isEmpty then
    emitGate Form.one lsb Form.zero
  for i in [:w - 1] do
    let nextCarry := Form.xor (Form.xor x[i + 1]! y[i + 1]!) sum[i + 1]!
    emitGate (Form.xor x[i]! y[i]!) (Form.xor y[i]! sum[i]!) (Form.xor x[i]! nextCarry)

def addMasked (x y : Bus) (mask : Bus := #[]) (aligned : Bool := false) : BuildM Bus := do
  let w := x.size
  assert! w >= 1 && y.size == w && (mask.isEmpty || mask.size == w)
  if aligned then align64
  let (pin, raw) ← allocRaw w
  modify fun s => { s with steps := s.steps.push (.addMasked pin x y mask) }
  let sum := if mask.isEmpty then raw else Bus.xor raw mask
  checkAdd x y sum
  return sum

def add (x y : Bus) : BuildM Bus :=
  addMasked x y #[] false

/-- Exact non-underflowing subtraction `diff = x - y` (`x ≥ y` enforced via `(w+1)`-bit `diff + y = x`). -/
def subNoBorrow (x y : Bus) (aligned : Bool := x.size >= 64) : BuildM Bus := do
  let w := x.size
  assert! w >= 1 && y.size <= w
  if aligned then align64
  let (pin, diff) ← allocRaw w
  let yExt := Bus.extend y w
  modify fun s => { s with steps := s.steps.push (.subExact pin x yExt) }
  checkAdd (Bus.extend diff (w + 1)) (Bus.extend yExt (w + 1)) (Bus.extend x (w + 1))
  return diff

def call (callee : String) (args : ArgBus) (retBits : Nat) (aligned : Bool := retBits >= 64)
    : BuildM Bus := do
  if aligned && retBits > 0 then align64
  let (retPin, out) ← if retBits > 0 then allocRaw retBits else pure (0, #[])
  let s ← get
  let idx := s.calls.size
  set { s with calls := s.calls.push { callee, args, retPin, retBits }, steps := s.steps.push (.call idx) }
  return out

def callArg (callee : String) (args : ArgBus) (retBits : Nat) : BuildM ArgBus := do
  let s ← get
  let idx := s.calls.size
  set { s with calls := s.calls.push { callee, args, retPin := 0, retBits }, steps := s.steps.push (.call idx) }
  return Array.ofFn fun (i : Fin retBits) => Arg.childOut idx i.val

def callInto (callee : String) (args : ArgBus) (expected : Bus) : BuildM Unit := do
  let s ← get
  let idx := s.calls.size
  set { s with calls := s.calls.push { callee, args, expected }, steps := s.steps.push (.call idx) }

private def packCSR (rows : Array Form) (totalRows : Nat) : CSR := Id.run do
  let mut offsets : Array Nat := Array.mkEmpty (totalRows + 1)
  let mut columns : Array Nat := #[]
  offsets := offsets.push 0
  for i in [:totalRows] do
    let f := rows[i]?.getD Form.zero
    columns := columns ++ f
    offsets := offsets.push columns.size
  return { offsets, columns }

def build (name : String) (minStrideLog : Nat := 0) (prog : BuildM Bus) : ChipDef :=
  let (output, s) := prog.run { name }
  let usedWords := (s.localBits + 63) / 64
  let wordStrideLog := max minStrideLog (ceilLog2 (max 1 usedWords))
  let usedPackets := (s.rowsA.size + 63) / 64
  let packetLog := ceilLog2 (max 1 usedPackets)
  let totalRows := 64 * (2 ^ packetLog)
  { body := {
      name
      usedWords
      wordStrideLog
      packetLog
      localA := packCSR s.rowsA totalRows
      localB := packCSR s.rowsB totalRows
      localC := packCSR s.rowsC totalRows
    }
    inputBits := s.inputBits
    localBits := s.localBits
    privSlots := s.privSlots
    steps     := s.steps
    calls     := s.calls
    output }

end BodyBuilder

end Ironwood.R1CS.Circuit
