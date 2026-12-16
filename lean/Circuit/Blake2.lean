import Circuit.Blake3

namespace Ironwood.R1CS.Circuit.Blake2

-- RFC 7693, full-length unkeyed BLAKE2s-256 and BLAKE2b-512.
def compressName (w : Nat) := if w == 32 then "blake2sCompress" else "blake2bCompress"

private def iv64 : Array Nat :=
  #[0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
    0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

private def iv (w i : Nat) : Nat := if w == 32 then (iv64[i]! >>> 32) else iv64[i]!

private def sigma : Array (Array Nat) := #[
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

def compressChip (w : Nat) : ChipDef :=
  BodyBuilder.build (compressName w) (minStrideLog := 0) do
    -- CV, 16 message words, low byte counter and final-block mask. All
    -- signature inputs are shorter than 2^32 bytes, so the high counter is zero.
    let inp ← BodyBuilder.inputs (26*w)
    let word := fun i => Bus.slice inp (i*w) w
    let mut v : Array Bus := Array.ofFn fun (i : Fin 16) =>
      if i.val < 8 then word i.val else
        let x := Bus.const (iv w (i.val-8)) w
        if i.val == 12 then Bus.xor x (word 24)
        else if i.val == 14 then Bus.xor x (word 25) else x
    let rounds := if w == 32 then 10 else 12
    for r in [:rounds] do
      let perm := sigma[r % 10]!
      for g in [:8] do
        let a := g % 4
        let diag := g / 4
        let b := 4 + (a + diag) % 4
        let c := 8 + (a + 2*diag) % 4
        let d := 12 + (a + 3*diag) % 4
        for k in [:2] do
          let p ← BodyBuilder.add v[a]! v[b]!
          let na ← BodyBuilder.addMasked p (word (8 + perm[2*g+k]!)) v[d]!
          let rd := if k == 0 then w / 2 else w / 4
          let rb := if w == 32 then (if k == 0 then 12 else 7) else (if k == 0 then 24 else 63)
          let nd := Bus.rotR (Bus.xor v[d]! na) rd
          let nc ← BodyBuilder.addMasked v[c]! nd v[b]!
          let nb := Bus.rotR (Bus.xor v[b]! nc) rb
          v := v.set! a na |>.set! b nb |>.set! c nc |>.set! d nd
    let digest := (Array.range 8).foldl (fun acc i =>
      acc ++ Bus.xor (word i) (Bus.xor v[i]! v[i+8]!)) #[]
    -- Most callers request the truncated 160-bit node. Keeping the remaining
    -- output affine also keeps a BLAKE2s invocation within 256 witness words.
    let node ← BodyBuilder.materialize (Bus.slice digest 0 160) true
    return node ++ digest.extract 160 digest.size

def initial (w : Nat) : ArgBus := (Array.range 8).foldl (fun acc i =>
  acc ++ ArgBus.const (iv w i ^^^ (if i == 0 then 0x01010000 + w else 0)) w) #[]

-- Return intermediate chaining values directly to the next compression.
def blockArgs (w : Nat) (cv data : ArgBus) (count : Nat) (last : Bool) : ArgBus :=
  assert! cv.size == 8*w && data.size <= 16*w
  cv ++ ArgBus.padZero data (16*w) ++ ArgBus.const count w ++
    ArgBus.const (if last then 2^w - 1 else 0) w

def seedState (w : Nat) (seed : Bus) : BuildM Bus :=
  BodyBuilder.call (compressName w) (blockArgs w (initial w) (ArgBus.ofBus seed) (2*w) false) (8*w)

def finalArgs (w : Nat) (cv data : ArgBus) (priorBytes : Nat) : BuildM ArgBus := do
  assert! data.size % 8 == 0
  let mut chain := cv
  let blocks := max 1 ((data.size + 16*w - 1) / (16*w))
  for i in [:blocks-1] do
    chain ← BodyBuilder.callArg (compressName w)
      (blockArgs w chain (data.extract (16*w*i) (16*w*(i+1))) (priorBytes+2*w*(i+1)) false) (8*w)
  return blockArgs w chain (data.extract (16*w*(blocks-1)) data.size) (priorBytes+data.size/8) true

def hash (w : Nat) (cv data : ArgBus) (priorBytes outBits : Nat) : BuildM Bus := do
  BodyBuilder.call (compressName w) (← finalArgs w cv data priorBytes) outBits

end Ironwood.R1CS.Circuit.Blake2
