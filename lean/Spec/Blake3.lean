import Spec.Bytes

/-! The 32-byte BLAKE3 hash and keyed hash. -/
namespace HashBased.BLAKE3

abbrev Word := BitVec 32

/-- A half-G updates four state words with three additions. -/
structure Quad where
  a : Word
  b : Word
  c : Word
  d : Word
  deriving DecidableEq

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

def compress (cv : Fin 8 → Word) (m : State) (lo hi len flags : Word) : Fin 8 → Word :=
  digest ((schedule 7 m).foldl advance (initial cv lo hi len flags))

abbrev CV := Vector Word 8

def iv : Vector Word 8 :=
  #v[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- Materialize each intermediate state so executing the functional word specification
once per domain key does not repeatedly evaluate the same earlier rounds. -/
def next (v : Vector Word 16) (op : HalfStep) : Vector Word 16 :=
  Vector.ofFn (advance v.get op)

def compressValue (cv : CV) (message : State) (counter length flags : Nat) : CV :=
  let start := initial cv.get (BitVec.ofNat 32 counter) (BitVec.ofNat 32 (counter >>> 32))
    (BitVec.ofNat 32 length) (BitVec.ofNat 32 flags)
  let state := (schedule 7 message).foldl next (Vector.ofFn start)
  Vector.ofFn (digest state.get)

def readWord (data : Array UInt8) (start : Nat) : Word :=
  BitVec.ofNat 32 <| (List.range 4).foldl (fun n j =>
    n + ((data[start + j]?.getD 0).toNat <<< (8 * j))) 0

def chunk (key : CV) (mode chunkIndex : Nat) (data : Array UInt8) (root : Bool) : CV := Id.run do
  let blocks := max 1 ((data.size + 63) / 64)
  let mut cv := key
  for i in [:blocks] do
    let start := 64 * i
    let flags := mode + (if i == 0 then 1 else 0) + (if i + 1 == blocks then 2 else 0) +
      (if root && i + 1 == blocks then 8 else 0)
    cv := compressValue cv (fun j => readWord data (start + 4 * j.val)) chunkIndex
      (min 64 (data.size - start)) flags
  return cv

/-- Hash all chunks. At each tree level an unpaired rightmost child advances to
the next level. Only the final compression receives ROOT. -/
def hashValue (key : CV) (mode : Nat) (data : Array UInt8) : Digest := Id.run do
  let count := max 1 ((data.size + 1023) / 1024)
  let mut level := (Array.range count).map fun i =>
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

def hash : HashBased.Blake3 where
  hash msg := hashValue iv 0 msg.data
  keyed key msg := hashValue (Vector.ofFn fun i => readWord key.toArray (4 * i.val)) 16 msg.toArray

end HashBased.BLAKE3
