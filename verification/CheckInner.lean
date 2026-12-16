import Std

/-! Executable differential test. Independent of the proof modules.
The pure compression routine below is from lean/Circuit/Blake3.lean. -/
def ivWords : Array UInt32 :=
  #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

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

def mul64 (a b : UInt64) : UInt64 := Id.run do
  let mut x := a
  let mut y := b
  let mut z := 0
  for _ in [:64] do
    if y &&& 1 == 1 then z := z ^^^ x
    y := y >>> 1
    x := (x <<< 1) ^^^ (if x >>> 63 == 1 then 0x1b else 0)
  return z

def mul (a b : Nat) : Nat :=
  let x := a.toUInt64
  let y := (a >>> 64).toUInt64
  let u := b.toUInt64
  let v := (b >>> 64).toUInt64
  let p := mul64 y v
  (mul64 x u ^^^ p).toNat |||
    ((mul64 x v ^^^ mul64 y u ^^^ mul64 2 p).toNat <<< 64)

def phi (a n : Nat) : Nat := Nat.repeat (fun x => mul x x) n a

def inv (a : Nat) : Nat := Id.run do
  let mut x := a
  for _ in [:126] do x := mul (mul x x) a
  return mul x x

def byte (a : Nat) : Nat := Id.run do
  let mut x := 0
  for i in [:8] do
    x := mul 0x033ce8beddc8a656 x ^^^ ((a >>> (7-i)) &&& 1)
  return x

def friendly : Array Nat :=
  #[byte 2,byte 4,byte 16,2,4,16,1 <<< 64].map fun g => mul g (inv (1 ^^^ g))

def skip (m : Array Nat) (z : Nat) : Nat := Id.run do
  let first := m.foldl (· ^^^ ·) 0
  let mut numer := 1
  let mut denom := 1
  let mut terms := 0
  for i in [:128] do
    let v := byte i
    let y := if i < 64 then 0 else if i == 64 then first else m[i-65]!
    if z == v then return y
    numer := mul numer (z ^^^ v)
    if i > 0 then denom := mul denom v
    if i ≥ 64 then terms := terms ^^^ mul y (inv (z ^^^ v))
  return mul terms (mul numer (inv denom))

def algebra (m : Nat) (clear ch : Array Nat) : Nat := Id.run do
  let y := friendly ++ ch.extract 0 (m-7)
  let mut e := 1
  let mut s := skip (clear.extract 0 63) ch[m-7]!
  for i in [:m] do
    let x := ch[m-6+i]!
    let a := clear[63+2*i]!
    let b := clear[64+2*i]!
    let eq := 1 ^^^ y[i]! ^^^ x
    e := mul e eq
    let c := s ^^^ mul y[i]! (a ^^^ b)
    s := mul eq (c ^^^ mul x (a ^^^ mul x b))
  let r := 2*m-6
  let a := clear[63+2*m]!
  let b := clear[64+2*m]!
  let mut v := a ^^^ mul ch[r]! b ^^^ mul ch[r+1]! (s ^^^ mul e (mul a b))
  let mut w := 1
  for j in [:7] do
    let i := 6-j
    let t := clear[65+2*m+i]!
    let rho := ch[r+3+i]!
    v := v ^^^ mul rho t ^^^ mul w (mul t t)
    w := mul w (phi rho ((129 - (64 >>> i)) % 128))
  return v

def word (a : Array UInt32) (i : Nat) : Nat :=
  a[i]!.toNat ||| (a[i+1]!.toNat <<< 32) ||| (a[i+2]!.toNat <<< 64) ||| (a[i+3]!.toNat <<< 96)

def squeeze (cv : Array UInt32) (msg : Array Nat) (bits nonce count : Nat) :
    Except String (Array UInt32 × Array Nat) := do
  let mut state := cv
  let mut block := #[]
  for v in msg do
    if block.size == 16 then
      state := (compressXofU32 state block 0 64 16).1
      block := #[]
    for i in [:4] do block := block.push ((v >>> (32*i)).toUInt32)
  if bits > 0 && block.size > 14 then
    state := (compressXofU32 state block 0 64 16).1
    block := #[]
  block := block ++ Array.replicate (16-block.size) 0
  if bits > 0 then
    if nonce ≥ 2^64-1 then throw "nonce overflow"
    block := (block.set! 14 nonce.toUInt32).set! 15 (nonce >>> 32).toUInt32
  else if nonce != 0 then throw "unexpected nonce"
  let (out,hi) := compressXofU32 state block 0 64 24
  if (word hi 4 >>> 64) ≥ 2^(64-bits) then throw "work tag"
  let mut data := hi.extract 0 (if bits > 0 then 6 else 8)
  for i in [:count] do
    if data.size ≥ 4*count then break
    let (a,b) := compressXofU32 state block (i+1).toUInt64 64 24
    data := data ++ a ++ b
  return (out,Array.ofFn fun i : Fin count => word data (4*i.val))

def transcript (tag : Bool) (m : Nat) (nonces cts : Array Nat) :
    Except String (Array UInt32 × Array Nat) := do
  let mut cv := Array.replicate 8 (0x60606060 : UInt32)
  let mut coins := #[]
  let mut pos := 0
  for step in [:m+10] do
    let len := if step == 0 then 0 else if step == 1 then 63 else if step ≤ m+2 then 2 else 1
    let bits := if !tag then 0 else if step == 1 then 8 else if 2 ≤ step && step < m+2 then 6 else 4
    let count := if step == 0 then m-7 else if step == m+2 then 3 else 1
    let (next,c) ← squeeze cv (cts.extract pos (pos+len)) bits nonces[step]! count
    if step == 1 && (Array.range 64).any (fun i => byte i == c[0]!) then throw "skip filter"
    if 2 ≤ step && step < m+2 then
      let y := if step < 9 then friendly[step-2]! else coins[step-9]!
      if c[0]! == 1 ^^^ y then throw "round filter"
    pos := pos+len
    coins := coins ++ c
    cv := next
  return (cv,coins)

-- Determine the binary trace functional on the word basis, then check
-- every entry of the duality matrix supplied by the fixture.
def checkDual (tau : Array Nat) : IO Unit := do
  let mut mask := 0
  for j in [:128] do
    let mut x := 1 <<< j
    let mut tr := 0
    for _ in [:128] do
      tr := tr ^^^ x
      x := mul x x
    unless tr ≤ 1 do throw (IO.userError "non-binary trace")
    mask := mask ||| (tr <<< j)
  for i in [:128] do
    for j in [:128] do
      let mut t := mask &&& mul tau[i]! (1 <<< j)
      for b in #[64,32,16,8,4,2,1] do t := t ^^^ (t >>> b)
      unless (t &&& 1 == 1) == (i == j) do throw (IO.userError "trace dual mismatch")

def eqTable (xs : Array Nat) (scale : Nat := 1) : Array Nat := Id.run do
  let mut a := #[scale]
  for x in xs do
    let b := a.map (mul x)
    a := (a.zipWith (· ^^^ ·) b) ++ b
  return a

-- Direct Lagrange interpolation and terminal mixing in column order A,B,C,Copy.
def factors (m port : Nat) (ch : Array Nat) : Array Nat × Array Nat := Id.run do
  let y := friendly ++ ch.extract 0 (m-7)
  let z := ch[m-7]!
  let r := 2*m-6
  let xs := ch.extract (m-6) r
  let mut e := 1
  for i in [:m] do e := mul e (1 ^^^ y[i]! ^^^ xs[i]!)
  let packets := eqTable xs
  let beta := ch[r]!
  let gamma := mul ch[r+1]! e
  let ports := eqTable (y.extract 0 port) ch[r+2]!
  let pts := (Array.range 64).map byte
  let mut lanes := #[]
  for a in pts do
    let mut num := 1
    let mut den := 1
    for b in pts do
      if a != b then
        num := mul num (z ^^^ b)
        den := mul den (a ^^^ b)
    lanes := lanes.push (mul num (inv den))
  return (packets ++ packets.map (mul beta) ++ packets.map (mul gamma) ++ ports, lanes)

-- Evaluate the linear map on the 128 basis elements once.
def switchTable (rho : Array Nat) : Array Nat := Id.run do
  let mut table := #[]
  for j in [:128] do
    let mut x := 1 <<< j
    for i in [:7] do
      x := x ^^^ mul rho[i]! (phi x (128 - (64 >>> i)))
    table := table.push x
  return table

def coefficients (m port : Nat) (ch tau : Array Nat) (cols : Array (Array Nat)) :
    Array Nat := Id.run do
  let (weights,lanes) := factors m port ch
  let table := switchTable (ch.extract (2*m-3) ch.size)
  let mut q := #[]
  for u in [:(cols.size/128)] do
    let mut v := 0
    for j in [:128] do
      let mut d := 0
      for k in cols[128*u+j]! do
        d := d ^^^ mul weights[k/64]! lanes[k%64]!
      if d != 0 then
        let mut x := 0
        for i in [:128] do
          if d.testBit i then x := x ^^^ table[i]!
        v := v ^^^ mul tau[j]! x
    q := q.push v
  return q

def main (args : List String) : IO Unit := do
  let a := ((← IO.FS.lines args[0]!).map fun s => s.toNat!)
  unless a[0]! == 0x033ce8beddc8a656 && a.extract 1 8 == friendly do
    throw (IO.userError "tower mismatch")
  let tau := a.extract 8 136
  checkDual tau
  let port := a[136]!
  let mut p := 138
  let mut cols := #[]
  for _ in [:a[137]!] do
    let size := a[p]!
    cols := cols.push (a.extract (p+1) (p+1+size))
    p := p+1+size
  for tag in #[false,true] do
    let m := a[p]!
    p := p+1
    let ns := a.extract p (p+m+10)
    p := p+m+10
    let len := 72+2*m
    let cts := a.extract p (p+len)
    let clear := a.extract (p+len) (p+2*len)
    p := p+2*len
    let (cv,ch) ← IO.ofExcept (transcript tag m ns cts)
    unless ch == a.extract p (p+2*m+4) do throw (IO.userError "challenge mismatch")
    p := p+ch.size
    unless #[word cv 0,word cv 4] == a.extract p (p+2) do throw (IO.userError "state mismatch")
    let v := algebra m clear ch
    unless v == a[p+2]! do throw (IO.userError "target mismatch")
    let n := a[p+3]!
    p := p+4
    let q := coefficients m port ch tau cols
    unless n*128 == cols.size do throw (IO.userError "column count mismatch")
    let mut dot := 0
    for u in [:n] do
      unless q[u]! == a[p+1]! do throw (IO.userError s!"coefficient mismatch at word {u}")
      dot := dot ^^^ mul a[p]! q[u]!
      p := p+2
    unless v == dot do throw (IO.userError "packed equation failed")
    IO.println s!"tagged={tag} rounds={m} challenges={ch.size} coefficients={n} target={v}"
  unless p == a.size do throw (IO.userError "extra input")
