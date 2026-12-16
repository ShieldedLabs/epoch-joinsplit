/-!
# Ironwood 64-Bit R1CS & Chip Circuit Model

The circuit model defines satisfaction at two levels.

1. **Chip-Agnostic 64-Bit R1CS (`Instance`):**
   - Power-of-two domain sizes: `2 ^ wordLog` 64-bit witness words, `2 ^ packetLog` 64-bit
     constraint packets, and `2 ^ portLog` 64-bit copy ports.
   - Words `0 .. publicWords - 1` match the public input, with bit `0` of word `0` fixed to `1`.
   - `a, b, c` map the witness to `2 ^ packetLog` 64-bit constraint words (`(Az) &&& (Bz) = Cz`).
   - `copy` maps the witness to `2 ^ portLog` 64-bit parity words (`Dz = 0#64`).

2. **Single-Invocation Chip Circuit (`ChipCircuit → Instance`):**
   - Each `ChipBody` uses `usedWords` private 64-bit witness words (`≤ 2 ^ wordStrideLog`) and
     `2 ^ packetLog` 64-bit constraint packets (`localA, localB, localC`), instantiated
     `invocations` times in `ChipGroup` at `wordBase + i * (2 ^ body.wordStrideLog)` and
     `packetBase + i * (2 ^ body.packetLog)`.
   - Local pin `0` reads the global affine unit bit `(0, 0)`; pin `q + 1` reads local bit `q`.
   - Copy ports combine whole 64-bit word incidences (`Port.words`), sub-word bit slices
     (`Port.runs`), and a 64-bit constant mask (`Port.constMask`), lowering directly to `Instance`.
-/

namespace Ironwood.R1CS

abbrev Word := BitVec 64
abbrev Witness (numWords : Nat) := Fin numWords → Word

/-- Pack 64 lane booleans (lane `0` = LSB) into a 64-bit `Word`. -/
def pack64 (lane : Fin 64 → Bool) : Word :=
  BitVec.ofNat 64 <| (List.finRange 64).foldl
    (fun acc k => if lane k then acc ||| (1 <<< k.val) else acc) 0

/-- Read bit `b` (`0 .. 63`) of witness word `w` (`false` if out of range). -/
def Witness.bit {n : Nat} (W : Witness n) (w b : Nat) : Bool :=
  if h : w < n then (W ⟨w, h⟩).getLsbD b else false

/-! ## 1. Chip-Agnostic 64-Bit R1CS + Copy Relation -/

/-- Reference to a single witness bit `(word, bit)`. -/
structure BitRef where
  word : Nat
  bit  : Nat
  deriving Inhabited, DecidableEq, Repr

/-- GF(2) linear combination (XOR) of witness bits for one scalar lane. -/
abbrev BitForm := Array BitRef

/-- 64 parallel scalar lanes forming one 64-bit constraint packet or copy port. -/
abbrev PacketRow := Fin 64 → BitForm

def evalBitForm {n : Nat} (W : Witness n) (f : BitForm) : Bool :=
  f.foldl (fun acc ref => acc ^^ W.bit ref.word ref.bit) false

def evalPacketRow {n : Nat} (W : Witness n) (row : PacketRow) : Word :=
  pack64 fun k => evalBitForm W (row k)

/-- Chip-agnostic 64-bit packed R1CS + Copy instance over power-of-two domains. -/
structure Instance where
  publicWords : Nat
  wordLog     : Nat
  packetLog   : Nat
  portLog     : Nat
  a           : Fin (2 ^ packetLog) → PacketRow
  b           : Fin (2 ^ packetLog) → PacketRow
  c           : Fin (2 ^ packetLog) → PacketRow
  copy        : Fin (2 ^ portLog)   → PacketRow

abbrev Instance.numWords   (I : Instance) : Nat := 2 ^ I.wordLog
abbrev Instance.numPackets (I : Instance) : Nat := 2 ^ I.packetLog
abbrev Instance.numPorts   (I : Instance) : Nat := 2 ^ I.portLog

def Instance.PublicHolds (I : Instance) (pub : Witness I.publicWords) (W : Witness I.numWords) : Prop :=
  0 < I.publicWords ∧ I.publicWords ≤ I.numWords ∧
  W.bit 0 0 = true ∧
  ∀ i : Fin I.publicWords, (if h : i.val < I.numWords then W ⟨i.val, h⟩ else 0#64) = pub i

/-- Ground-truth satisfaction of a 64-bit R1CS + Copy instance. -/
def Instance.Satisfies (I : Instance) (pub : Witness I.publicWords) (W : Witness I.numWords) : Prop :=
  I.PublicHolds pub W ∧
  (∀ r : Fin I.numPackets,
    evalPacketRow W (I.a r) &&& evalPacketRow W (I.b r) = evalPacketRow W (I.c r)) ∧
  (∀ p : Fin I.numPorts,
    evalPacketRow W (I.copy p) = 0#64)

/-! ## 2. Single-Invocation Chip Circuit Lowering to `Instance` -/

inductive Side where
  | a | b | c
  deriving DecidableEq, Repr, Inhabited

/-- Compressed sparse rows over chip-local pin indices. -/
structure CSR where
  offsets : Array Nat
  columns : Array Nat
  deriving Inhabited, DecidableEq, Repr

def CSR.pins (m : CSR) (eqIdx : Nat) : Array Nat :=
  m.columns.extract (m.offsets[eqIdx]?.getD 0) (m.offsets[eqIdx + 1]?.getD 0)

/-- Reusable single-invocation chip definition occupying `usedWords` (`≤ 2 ^ wordStrideLog`)
64-bit witness words and `2 ^ packetLog` 64-bit constraint packets. Pin `0` reads the global
unit bit `(0, 0)`; pin `q + 1` reads local bit `q` (`word = q / 64, bit = q % 64`). -/
structure ChipBody where
  name          : String
  usedWords     : Nat
  wordStrideLog : Nat
  packetLog     : Nat
  localA        : CSR
  localB        : CSR
  localC        : CSR
  deriving Inhabited, Repr

abbrev ChipBody.wordStride (body : ChipBody) : Nat := 2 ^ body.wordStrideLog
abbrev ChipBody.packets    (body : ChipBody) : Nat := 2 ^ body.packetLog

def ChipBody.csr (body : ChipBody) : Side → CSR
  | .a => body.localA
  | .b => body.localB
  | .c => body.localC

/-- Placement of `invocations` instances of `body` starting at `wordBase` and `packetBase`. -/
structure ChipGroup where
  body        : ChipBody
  invocations : Nat
  wordBase    : Nat
  packetBase  : Nat
  deriving Inhabited, Repr

/-- Map local pin `p` of invocation `i` in group `g` to its global `(word, bit)`. -/
def ChipGroup.pinRef (g : ChipGroup) (i p : Nat) : BitRef :=
  if p = 0 then
    { word := 0, bit := 0 }
  else
    let q := p - 1
    { word := g.wordBase + i * g.body.wordStride + q / 64, bit := q % 64 }

/-- Local `BitForm` contributed by group `g` at global packet `r`, lane `k` on side `s`. -/
def ChipGroup.laneForm (g : ChipGroup) (s : Side) (r : Nat) (k : Fin 64) : BitForm :=
  if r < g.packetBase then #[]
  else
    let rel := r - g.packetBase
    let i := rel / g.body.packets
    let pkt := rel % g.body.packets
    if i < g.invocations then
      ((g.body.csr s).pins (64 * pkt + k.val)).map (g.pinRef i)
    else #[]

/-- Contiguous sub-word slice copying `len` bits from `word[srcBit ..]` into port `[dstLane ..]`. -/
structure BitRun where
  word    : Nat
  srcBit  : Nat
  dstLane : Nat
  len     : Nat
  deriving Inhabited, DecidableEq, Repr

/-- One 64-bit copy port combining whole 64-bit word incidences (`I_64`), sub-word `BitRun`s,
and a 64-bit constant parity mask (`constMask`, backed by the global unit bit `(0, 0)`). -/
structure Port where
  words     : Array Nat
  runs      : Array BitRun := #[]
  constMask : Word := 0#64
  deriving Inhabited, DecidableEq, Repr

def Port.toPacketRow (port : Port) : PacketRow := fun k =>
  let base : BitForm := if port.constMask.getLsbD k.val then #[{ word := 0, bit := 0 }] else #[]
  let fromWords := port.words.foldl (fun acc w => acc.push { word := w, bit := k.val }) base
  port.runs.foldl (fun acc r =>
    if r.dstLane ≤ k.val && k.val < r.dstLane + r.len then
      acc.push { word := r.word, bit := r.srcBit + (k.val - r.dstLane) }
    else acc) fromWords

/-- Complete chip-structured 64-bit circuit over power-of-two domains. -/
structure ChipCircuit where
  publicWords : Nat
  wordLog     : Nat
  packetLog   : Nat
  portLog     : Nat
  groups      : Array ChipGroup
  ports       : Array Port
  deriving Inhabited, Repr

abbrev ChipCircuit.numWords   (C : ChipCircuit) : Nat := 2 ^ C.wordLog
abbrev ChipCircuit.numPackets (C : ChipCircuit) : Nat := 2 ^ C.packetLog
abbrev ChipCircuit.numPorts   (C : ChipCircuit) : Nat := 2 ^ C.portLog

/-- Lower a `ChipCircuit` directly into a chip-agnostic `Instance` (unused tail ports are empty). -/
def ChipCircuit.toInstance (C : ChipCircuit) : Instance where
  publicWords := C.publicWords
  wordLog     := C.wordLog
  packetLog   := C.packetLog
  portLog     := C.portLog
  a           := fun r k => C.groups.foldl (fun acc g => acc ++ g.laneForm .a r.val k) #[]
  b           := fun r k => C.groups.foldl (fun acc g => acc ++ g.laneForm .b r.val k) #[]
  c           := fun r k => C.groups.foldl (fun acc g => acc ++ g.laneForm .c r.val k) #[]
  copy        := fun p => (C.ports[p.val]?.getD ⟨#[], #[], 0#64⟩).toPacketRow

/-- Satisfaction of a `ChipCircuit` is definitionally satisfaction of its lowered `Instance`. -/
abbrev ChipCircuit.Satisfies (C : ChipCircuit) (pub : Witness C.publicWords) (W : Witness C.numWords) : Prop :=
  C.toInstance.Satisfies pub W

end Ironwood.R1CS
