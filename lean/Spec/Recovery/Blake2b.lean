import Spec.Bytes

/-! RFC 7693 BLAKE2b-512 with the 16-byte personalization field from
the BLAKE2 parameter block. Recovery uses the unkeyed sequential mode. -/
namespace RecoveryJoinSplit.Blake2b
open HashBased

abbrev W := BitVec 64
private abbrev CV := Vector W 8

def iv : CV := #v[
  0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
  0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

def permutations : Array (Array Nat) := #[
  #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
  #[14,10,4,8,9,15,13,6,1,12,0,2,11,7,5,3],
  #[11,8,12,0,5,2,15,13,10,14,3,6,7,1,9,4],
  #[7,9,3,1,13,12,11,14,2,6,5,10,4,0,15,8],
  #[9,0,5,7,2,4,10,15,14,1,11,12,6,8,3,13],
  #[2,12,6,10,0,11,8,3,4,13,7,5,15,14,1,9],
  #[12,5,1,15,14,13,4,10,0,7,6,3,9,2,8,11],
  #[13,11,7,14,12,1,3,9,5,0,15,4,8,6,2,10],
  #[6,15,14,9,11,3,0,8,12,2,13,7,1,4,10,5],
  #[10,2,8,4,7,6,1,5,15,11,9,14,3,12,13,0]]

def readWord (b : Array UInt8) (off : Nat) : W :=
  BitVec.ofNat 64 <| (List.range 8).foldr (fun i n => (b[off+i]?.getD 0).toNat + 256*n) 0

def mix (v : Array W) (a b c d : Nat) (x y : W) : Array W :=
  let a₁ := v[a]! + v[b]! + x
  let d₁ := (v[d]! ^^^ a₁).rotateRight 32
  let c₁ := v[c]! + d₁
  let b₁ := (v[b]! ^^^ c₁).rotateRight 24
  let a₂ := a₁ + b₁ + y
  let d₂ := (d₁ ^^^ a₂).rotateRight 16
  let c₂ := c₁ + d₂
  let b₂ := (b₁ ^^^ c₂).rotateRight 63
  v.set! a a₂ |>.set! b b₂ |>.set! c c₂ |>.set! d d₂

def compress (cv : CV) (message : Vector W 16) (counter : Nat) (last : Bool) : CV := Id.run do
  let mut v := cv.toArray ++ iv.toArray
  v := v.set! 12 (v[12]! ^^^ BitVec.ofNat 64 counter)
  v := v.set! 13 (v[13]! ^^^ BitVec.ofNat 64 (counter >>> 64))
  if last then v := v.set! 14 (~~~v[14]!)
  for r in [:12] do
    let s := permutations[r % 10]!
    for j in [:8] do
      let a := j%4
      let d := j/4
      v := mix v a (4+(a+d)%4) (8+(a+2*d)%4) (12+(a+3*d)%4)
        message[s[2*j]!]! message[s[2*j+1]!]!
  return Vector.ofFn fun i => cv.get i ^^^ v[i.val]! ^^^ v[i.val+8]!

def hash (personal : Bytes 16) (message : Array UInt8) : Bytes 64 := Id.run do
  let mut cv : CV := Vector.ofFn fun i =>
    iv.get i ^^^ (if i.val = 0 then 0x01010040 else if i.val ≥ 6 then
      readWord personal.toArray (8*(i.val-6)) else 0)
  let count := max 1 ((message.size + 127)/128)
  for i in [:count] do
    let block := Vector.ofFn fun j : Fin 16 => readWord message (128*i+8*j.val)
    cv := compress cv block (min message.size (128*(i+1))) (i+1 == count)
  return Vector.ofFn fun i => (cv[i.val/8]!.toNat >>> (8*(i.val%8))).toUInt8

end RecoveryJoinSplit.Blake2b
