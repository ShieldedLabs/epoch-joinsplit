module
public import Rust.Leaf.Types
public import Ironwood.Commitment.Layout

@[expose] public section
noncomputable section
open Aeneas.Std Result
open Ironwood.Commitment Ironwood.Inner

/-- Semantics of the 64 by 64 carryless multiply primitive. This is the
only multiplication assumed by the scalar inversion path. -/
def core.core_arch.aarch64.neon.generated.vmull_p64 (a b : U64) : Result U128 :=
  ok ⟨BitVec.ofNat 128 (clmulNat a.val b.val)⟩

namespace epoch_joinsplit.field.gf128
namespace F128
def lo (x : F128) : Result U64 := ok ⟨BitVec.ofFin (LaneCodec.halves x 0)⟩
def hi (x : F128) : Result U64 := ok ⟨BitVec.ofFin (LaneCodec.halves x 1)⟩

def Insts.CoreCloneClone.clone (x : F128) : Result F128 := ok x
def ZERO : Result F128 := ok 0
def ONE : Result F128 := ok 1
def to_neon (x : F128) : Result (BitVec 128) := ok (LaneCodec.bits x)
def from_neon (x : BitVec 128) : Result F128 := ok (LaneCodec.bits.symm x)

end F128
end epoch_joinsplit.field.gf128

/-- Model only the two-limb transmute used by the extracted F128 constructor.
A different input or result type requires its own layout justification. -/
class FromLimbPair (α : Type) where
  pack : U64 → U64 → α

instance : FromLimbPair epoch_joinsplit.field.gf128.F128 where
  pack lo hi := LaneCodec.bits.symm (hi.bv ++ lo.bv)

def core.intrinsics.transmute (α : Type) [FromLimbPair α]
    (words : Aeneas.Std.Array U64 2#usize) : Result α :=
  match words.val with
  | [lo,hi] => ok (FromLimbPair.pack lo hi)
  | _ => fail .panic

/- Instruction semantics for little-endian AArch64. Each table index is a
byte. Out-of-range indices contribute zero, as in TBL with one register. -/
namespace Ironwood.Neon
abbrev V := BitVec 128
abbrev Lane := BitVec 64

def low (x : V) : Lane := x.extractLsb' 0 64
def high (x : V) : Lane := x.extractLsb' 64 64
def lanes (f : Lane → Lane) (x : V) : V := f (high x) ++ f (low x)
def ext (n : I32) (x y : V) : Result V :=
  if n.val = 1 then ok (low y ++ high x)
  else if n.val = 0 then ok x else fail .panic

def lookup (t : V) (i : BitVec 8) : BitVec 8 :=
  if i.toNat < 16 then t.extractLsb' (8 * i.toNat) 8 else 0

def tableLane (t : V) (x : Lane) : Lane :=
  let byte := fun i => lookup t (x.extractLsb' (8*i) 8)
  byte 7 ++ byte 6 ++ byte 5 ++ byte 4 ++ byte 3 ++ byte 2 ++ byte 1 ++ byte 0

end Ironwood.Neon

open Ironwood.Neon
namespace core.core_arch.arm_shared.neon.generated
def vreinterpretq_u32_p64 (x : V) := ok x
def vreinterpretq_u64_u8 (x : V) := ok x
def vreinterpretq_u8_u64 (x : V) := ok x
def vreinterpretq_u8_p128 (x : U128) := ok x.bv
def vreinterpretq_u64_p128 (x : U128) := ok x.bv
def vreinterpretq_p64_p128 (x : U128) := ok x.bv
def vaddq_p64 (x y : V) := ok (x ^^^ y)
def veorq_u64 (x y : V) := ok (x ^^^ y)
def vcreate_u64 (x : U64) := ok x.bv
def vcombine_u64 (lo hi : Lane) := ok (hi ++ lo)
def vdupq_n_u64 (x : U64) := ok (x.bv ++ x.bv)
def vextq_u64 := ext
def vgetq_lane_p64 (n : I32) (x : V) : Result U64 :=
  if n.val = 0 then ok ⟨low x⟩ else if n.val = 1 then ok ⟨high x⟩ else fail .panic
def vshlq_n_u64 (n : I32) (x : V) := ok (lanes (· <<< n.val.toNat) x)
def vshrq_n_u64 (n : I32) (x : V) := ok (lanes (· >>> n.val.toNat) x)
end core.core_arch.arm_shared.neon.generated

namespace core.core_arch.aarch64.neon.generated
def larger (x y : BitVec 32) := if x.toNat ≤ y.toNat then y else x
def vmaxvq_u32 (x : V) : Result U32 :=
  ok ⟨larger (larger (x.extractLsb' 0 32) (x.extractLsb' 32 32))
          (larger (x.extractLsb' 64 32) (x.extractLsb' 96 32))⟩

def vreinterpretq_p64_u64 (x : V) := ok x
def vreinterpretq_u64_p64 (x : V) := ok x
def vextq_p64 := ext
def veor3q_u64 (x y z : V) := ok (x ^^^ y ^^^ z)
def vzip1q_u64 (x y : V) := ok (low y ++ low x)
def vzip2q_u64 (x y : V) := ok (high y ++ high x)
def vmull_high_p64 (x y : V) := vmull_p64 ⟨high x⟩ ⟨high y⟩
def vqtbl1q_u8 (t x : V) := ok (lanes (tableLane t) x)
end core.core_arch.aarch64.neon.generated

def core.slice.raw.from_ref {T : Type _} (x : T) : Result (Slice T) :=
  ok (.from [x] (by scalar_tac))

def alloc.vec.Vec.pop {T : Type _} (_ : Type _) (v : alloc.vec.Vec T) :
    Result (Option T × alloc.vec.Vec T) :=
  ok (v.val.getLast?,.from v.val.dropLast (by
    have := v.property
    rw [List.length_dropLast]
    omega))

namespace epoch_joinsplit.compression

namespace B3
abbrev Word := BitVec 32
structure Quad where
  a : Word
  b : Word
  c : Word
  d : Word
def half (q : Quad) (m : Word) (rd rb : Nat) : Quad :=
  let a := q.a + q.b + m
  let d := (q.d ^^^ a).rotateRight rd
  let c := q.c + d
  let b := (q.b ^^^ c).rotateRight rb
  ⟨a, b, c, d⟩
abbrev State := Fin 16 → Word
abbrev Slots := Fin 16 × Fin 16 × Fin 16 × Fin 16
def select (s : State) (k : Slots) : Quad := ⟨s k.1, s k.2.1, s k.2.2.1, s k.2.2.2⟩
def replace (s : State) (k : Slots) (q : Quad) : State := fun i =>
  if i = k.1 then q.a else if i = k.2.1 then q.b else if i = k.2.2.1 then q.c
  else if i = k.2.2.2 then q.d else s i
structure HalfStep where
  k : Slots
  m : Word
  rd : Nat
  rb : Nat
def advance (s : State) (op : HalfStep) : State :=
  replace s op.k (half (select s op.k) op.m op.rd op.rb)
def quarterSlots : List Slots :=
  [(0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15),
   (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)]
def perm : Vector (Fin 16) 16 :=
  #v[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
def roundOps (m : State) : List HalfStep := quarterSlots.zipIdx.flatMap fun (k, j) =>
  [⟨k, m (Fin.ofNat 16 (2 * j)), 16, 12⟩, ⟨k, m (Fin.ofNat 16 (2 * j + 1)), 8, 7⟩]
def schedule : Nat → State → List HalfStep
  | 0, _ => []
  | n + 1, m => roundOps m ++ schedule n (fun i => m (perm.get i))
def initial (cv : Fin 8 → Word) (counterLo counterHi len flags : Word) : State :=
  fun i => if h : i.val < 8 then cv ⟨i, h⟩ else
    (#v[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
      counterLo, counterHi, len, flags] : Vector Word 8).get (Fin.ofNat 8 i.val)
def digest (s : State) : Fin 8 → Word :=
  fun i => s (Fin.ofNat 16 i.val) ^^^ s (Fin.ofNat 16 (i.val + 8))
abbrev CV := Vector Word 8
def iv : CV :=
  #v[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
def next (v : Vector Word 16) (op : HalfStep) : Vector Word 16 :=
  Vector.ofFn (advance v.get op)
def compressValue (cv : CV) (message : State) (counter length flags : Nat) : CV :=
  let start := initial cv.get (BitVec.ofNat 32 counter) (BitVec.ofNat 32 (counter >>> 32))
    (BitVec.ofNat 32 length) (BitVec.ofNat 32 flags)
  let state := (schedule 7 message).foldl next (Vector.ofFn start)
  Vector.ofFn (digest state.get)
def readWord (data : _root_.Array UInt8) (start : Nat) : Word :=
  BitVec.ofNat 32 <| (List.range 4).foldl (fun n j =>
    n + ((data[start + j]?.getD 0).toNat <<< (8 * j))) 0
def chunk (key : CV) (mode chunkIndex : Nat) (data : _root_.Array UInt8) (root : Bool) : CV := Id.run do
  let blocks := max 1 ((data.size + 63) / 64)
  let mut cv := key
  for i in [:blocks] do
    let start := 64 * i
    let flags := mode + (if i == 0 then 1 else 0) + (if i + 1 == blocks then 2 else 0) +
      (if root && i + 1 == blocks then 8 else 0)
    cv := compressValue cv (fun j => readWord data (start + 4 * j.val)) chunkIndex
      (min 64 (data.size - start)) flags
  return cv
def hashValue (key : CV) (mode : Nat) (data : _root_.Array UInt8) : Vector UInt8 32 := Id.run do
  let count := max 1 ((data.size + 1023) / 1024)
  let mut level := (_root_.Array.range count).map fun i =>
    chunk key mode i (data.extract (1024 * i) (1024 * (i + 1))) (count == 1)
  if count > 1 then
    for _ in [:(count - 1).log2 + 1] do
      let mut parents := #[]
      for j in [:level.size / 2] do
        let block := level[2 * j]! ++ level[2 * j + 1]!
        parents := parents.push (compressValue key block.get 0 64 (mode + 4 + (if level.size == 2 then 8 else 0)))
      if level.size % 2 == 1 then parents := parents.push level.back!
      level := parents
  let result := level[0]!
  return Vector.ofFn fun i => (result[i.val / 4]!.toNat >>> (8 * (i.val % 4))).toUInt8
end B3

def digestToArray (d : Vector UInt8 32) : Aeneas.Std.Array U8 32#usize :=
  .make 32#usize (d.toList.map fun b => (⟨b.toBitVec⟩ : U8)) (by simp)

def sliceToBytes (s : Slice U8) : _root_.Array UInt8 :=
  (s.val.map fun b => UInt8.ofBitVec b.bv).toArray

def hash_bytes (data : Slice U8) : Result (Aeneas.Std.Array U8 32#usize) :=
  ok (digestToArray (B3.hashValue B3.iv 0 (sliceToBytes data)))

def derive_key_concat (context : Str) (pref data : Slice U8) :
    Result (Aeneas.Std.Array U8 32#usize) :=
  let ctxDigest := B3.hashValue B3.iv 32 (sliceToBytes context)
  let ctxKey := Vector.ofFn fun i : Fin 8 =>
    B3.readWord ctxDigest.toArray (4 * i.val)
  ok (digestToArray (B3.hashValue ctxKey 64
    (sliceToBytes pref ++ sliceToBytes data)))

end epoch_joinsplit.compression
