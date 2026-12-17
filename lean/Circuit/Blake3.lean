import Circuit.Builder

namespace Ironwood.R1CS.Circuit

namespace Blake3

def compressName : String := "blake3Compress"

def ivWords : Array UInt32 :=
  #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

def ivBus : Bus :=
  ivWords.foldl (fun acc w => acc ++ Bus.const w.toNat 32) #[]

def ivArg : ArgBus := ArgBus.ofBus ivBus

def compressXofU32 (cv : Array UInt32) (m : Array UInt32) (counter : UInt64) (len flags : UInt32) : Array UInt32 × Array UInt32 := Id.run do
  let mixIdx : Array (Nat × Nat × Nat × Nat) :=
    #[(0,4,8,12), (1,5,9,13), (2,6,10,14), (3,7,11,15),
      (0,5,10,15), (1,6,11,12), (2,7,8,13), (3,4,9,14)]
  let perm : Array Nat := #[2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8]
  let rotr (x : UInt32) (r : UInt32) : UInt32 := (x >>> r) ||| (x <<< (32 - r))
  let mut s : Array UInt32 :=
    #[cv[0]!, cv[1]!, cv[2]!, cv[3]!, cv[4]!, cv[5]!, cv[6]!, cv[7]!,
      ivWords[0]!, ivWords[1]!, ivWords[2]!, ivWords[3]!,
      counter.toUInt32, (counter >>> 32).toUInt32, len, flags]
  let mut msg := m
  for r in [:7] do
    for j in [:8] do
      let (a, b, c, d) := mixIdx[j]!
      for (mx, rd, rb) in #[(msg[2 * j]!, (16 : UInt32), (12 : UInt32)), (msg[2 * j + 1]!, 8, 7)] do
        let va := s[a]! + s[b]! + mx
        let vd := rotr (s[d]! ^^^ va) rd
        let vc := s[c]! + vd
        let vb := rotr (s[b]! ^^^ vc) rb
        s := s.set! a va |>.set! b vb |>.set! c vc |>.set! d vd
    if r < 6 then
      msg := perm.map fun i => msg[i]!
  let low := Array.ofFn fun (i : Fin 8) => s[i.val]! ^^^ s[i.val + 8]!
  let high := Array.ofFn fun (i : Fin 8) => s[i.val + 8]! ^^^ cv[i.val]!
  return (low, high)

private def contextKey (context : String) (flags : UInt32) : ArgBus := Id.run do
  let bytes := context.toUTF8.data
  assert! bytes.size <= 64
  let words : Array UInt32 := Array.ofFn fun (i : Fin 16) =>
    let base := 4 * i.val
    let b0 := (bytes[base]?.getD 0).toUInt32
    let b1 := (bytes[base + 1]?.getD 0).toUInt32 <<< 8
    let b2 := (bytes[base + 2]?.getD 0).toUInt32 <<< 16
    let b3 := (bytes[base + 3]?.getD 0).toUInt32 <<< 24
    b0 ||| b1 ||| b2 ||| b3
  let (out, _) := compressXofU32 ivWords words 0 bytes.size.toUInt32 (1 ||| 2 ||| 8 ||| flags)
  let bus := out.foldl (fun acc w => acc ++ Bus.const w.toNat 32) #[]
  return ArgBus.ofBus bus

/-- Single-block DERIVE_KEY_CONTEXT, for static BLAKE3.derive_key contexts. -/
def deriveKeyContext (context : String) := contextKey context 32

def chunkStart : Nat := 1
def chunkEnd   : Nat := 2
def parentFlag : Nat := 4
def rootFlag   : Nat := 8
def keyedFlag  : Nat := 16

private def mixPairs : Array ((Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) :=
  #[((0, 4, 8, 12), (1, 5, 9, 13)),
    ((2, 6, 10, 14), (3, 7, 11, 15)),
    ((0, 5, 10, 15), (1, 6, 11, 12)),
    ((2, 7, 8, 13), (3, 4, 9, 14))]

private def msgPerm : Array Nat :=
  #[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]

private def addPair32 (x0 y0 m0 x1 y1 m1 : Bus) : BuildM (Bus × Bus) := do
  let s0 ← BodyBuilder.addMasked x0 y0 m0 (aligned := true)
  let s1 ← BodyBuilder.addMasked x1 y1 m1 (aligned := false)
  return (s0, s1)

/-- Emit the rounds on a 896-bit compression input, including affine message buses. -/
def compressBody (inp : Bus) (fullOutput : Bool) : BuildM Bus := do
    assert! inp.size == 896
    let word32 (k : Nat) : Bus := Bus.slice inp (32 * k) 32
    let mut state : Array Bus := Array.ofFn fun (i : Fin 16) =>
      if i.val < 8 then word32 i.val
      else if i.val < 12 then Bus.const ivWords[i.val - 8]!.toNat 32
      else word32 (24 + (i.val - 12))
    let mut msgIdx : Array Nat := Array.ofFn fun (i : Fin 16) => i.val
    for round in [:7] do
      let msg (k : Nat) : Bus := word32 (8 + msgIdx[k]!)
      for pairIdx in [:4] do
        let ((a0, b0, c0, d0), (a1, b1, c1, d1)) := mixPairs[pairIdx]!
        for (parity, dr, br) in #[(0, 16, 12), (1, 8, 7)] do
          let m0 := msg (4 * pairIdx + parity)
          let m1 := msg (4 * pairIdx + 2 + parity)
          let (p0, p1) ← addPair32 state[a0]! state[b0]! #[] state[a1]! state[b1]! #[]
          let (na0, na1) ← addPair32 p0 m0 state[d0]! p1 m1 state[d1]!
          let nd0 := Bus.rotR (Bus.xor state[d0]! na0) dr
          let nd1 := Bus.rotR (Bus.xor state[d1]! na1) dr
          let (nc0, nc1) ← addPair32 state[c0]! nd0 state[b0]! state[c1]! nd1 state[b1]!
          let nb0 := Bus.rotR (Bus.xor state[b0]! nc0) br
          let nb1 := Bus.rotR (Bus.xor state[b1]! nc1) br
          state := state.set! a0 na0 |>.set! b0 nb0 |>.set! c0 nc0 |>.set! d0 nd0
                        |>.set! a1 na1 |>.set! b1 nb1 |>.set! c1 nc1 |>.set! d1 nd1
      if round < 6 then
        msgIdx := msgPerm.map fun i => msgIdx[i]!
    let rawDigest : Bus := (Array.range 8).foldl
      (fun acc i => acc ++ Bus.xor state[i]! state[i + 8]!) #[]
    let high := if fullOutput then (Array.range 8).foldl
      (fun acc i => acc ++ Bus.xor state[i + 8]! (word32 i)) #[] else #[]
    BodyBuilder.materialize (rawDigest ++ high) (aligned := true)

private def compressChip (name : String) (fullOutput : Bool) : ChipDef :=
  BodyBuilder.build name (minStrideLog := 8) do
    compressBody (← BodyBuilder.inputs 896) fullOutput

def blake3CompressChip : ChipDef := compressChip compressName false

/-- Wide BLAKE3 output for transcripts. The chaining value is its low half. -/
def xofName := "blake3CompressXof"
def xofChip : ChipDef := compressChip xofName true

def compressArgs (cv : ArgBus) (blockData : ArgBus) (counter byteLen flags : Nat) : ArgBus :=
  assert! cv.size == 256 && blockData.size <= 512
  cv ++ ArgBus.padZero blockData 512 ++
    ArgBus.const counter 64 ++ ArgBus.const byteLen 32 ++ ArgBus.const flags 32

end Blake3

end Ironwood.R1CS.Circuit
