import Circuit.Builder

/-! Standalone Pallas arithmetic over the packed binary R1CS. All integers are LSB first.
The field frames receive canonical 255-bit inputs. Public entry points below check that
invariant once, and reduction re-establishes it for every computed field element. -/
namespace Ironwood.R1CS.Circuit.Pallas
open BodyBuilder

def modulus : Nat := 2^254 + 45560315531419706090280762371685220353
private def width := 255

private def trailingZeros (n : Nat) := (Int.ofNat n).trailingZeros

private def shift (x : Bus) (n : Nat) := Array.replicate n Form.zero ++ x

/-- (hi << k) + lo. Copy low bits as affine forms instead of allocating an adder for them. -/
private def addShift (hi : Bus) (k : Nat) (lo : Bus) (w : Nat) : BuildM Bus := do
  if k >= w then return Bus.extend lo w
  let prefixBits := Bus.extend lo k
  if lo.size <= k then return Bus.extend (prefixBits ++ hi) w
  let upper ← add (Bus.extend hi (w-k)) (Bus.extend (lo.extract k lo.size) (w-k))
  return prefixBits ++ upper

private def subtract (x y : Bus) : BuildM Bus := do
  return Bus.inv (← add (Bus.inv x) (Bus.extend y x.size))

private def schoolbook (x y : Bus) (square : Bool) : BuildM Bus := do
  let n := x.size
  let mut acc : Bus := #[]
  if square then
    for j in [:n] do
      -- Diagonal bits have no product gate. The off-diagonal terms occur twice.
      let mut partials : Bus := #[]
      for i in [:j] do partials := partials.push (← product x[i]! x[j]!)
      acc ← addShift partials (j+1) acc (2*j+2)
      acc ← addShift #[x[j]!] (2*j) acc (2*j+2)
  else
    for j in [:n] do
      let mut partials : Bus := #[]
      for a in x do partials := partials.push (← product a y[j]!)
      acc ← addShift partials j acc (n+j+1)
  return Bus.extend acc (2*n)

/-- Exact unsigned Karatsuba. The middle coefficient fits in n+1 bits.
The final assembly uses disjoint low and high products. -/
private partial def wideProduct (x y : Bus) (square : Bool) (cutoff : Nat) : BuildM Bus := do
  let n := x.size
  if n <= cutoff then return ← schoolbook x y square
  let k := (n+1)/2
  let xl := x.extract 0 k
  let xh := x.extract k n
  let yl := y.extract 0 k
  let yh := y.extract k n
  let l ← wideProduct xl yl square cutoff
  let h ← wideProduct xh yh square cutoff
  let xs ← add (Bus.extend xl (k+1)) (Bus.extend xh (k+1))
  let ys ← if square then pure xs else add (Bus.extend yl (k+1)) (Bus.extend yh (k+1))
  let both ← wideProduct xs ys square cutoff
  let w := n+1
  let ends ← add (Bus.extend l w) (Bus.extend h w)
  let mid ← subtract (Bus.extend both w) ends
  addShift mid k (l ++ h) (2*n)

private def squareName (bits : Nat) := "integerSquare" ++ toString bits

private def squareFrame (bits cutoff : Nat) : ChipDef := build (squareName bits) 0 do
  let x ← inputs bits
  wideProduct x x true cutoff

private def evalWidth (k j : Nat) := k + (1 + 2^j + 2^(2*j)).log2 + 1

/-- One Toom-3 level at 0, 1, 2, 4 and infinity. Positive evaluation points
keep witness generation unsigned. The interpolated cubic coefficient needs one
exact division by three; the equality below independently constrains the hint. -/
private def toomProduct (x y : Bus) (square : Bool) (cutoff : Nat) : BuildM Bus := do
  let k := (x.size+2)/3
  let split := fun (z : Bus) => (Bus.slice z 0 k, Bus.slice z k k, Bus.extend (z.extract (2*k) z.size) k)
  let (x0,x1,x2) := split x
  let (y0,y1,y2) := split y
  -- Squaring's smaller children pack into 64/128-packet frames. Splitting the
  -- larger general products increases their total padded packet count.
  let multiply := fun (l r : Bus) => if square then
    call (squareName l.size) (ArgBus.ofBus l) (2*l.size) false
    else wideProduct l r false cutoff
  let a ← multiply x0 y0
  let e ← multiply x2 y2
  let mut vals : Array Bus := #[]
  let w := 2*k+5
  for j in [:3] do
    -- Evaluate the operand polynomials at t=2^j.
    let eval := fun (lo mid hi : Bus) => do
      let top ← addShift hi j mid (k+j+1)
      addShift top j lo (evalWidth k j)
    let l ← eval x0 x1 x2
    let r ← if square then pure l else eval y0 y1 y2
    let f ← multiply l r
    -- (f(t)-a)/t - e*t^3 = b + t*c + t²*d. Only low w bits
    -- are needed. One spare bit survives the later exact division by two.
    let v ← subtract (Bus.extend f (w+j)) a
    vals := vals.push (← subtract (v.extract j v.size) (shift e (3*j)))
  let m ← subtract vals[1]! vals[0]!                 -- c+3d
  let twiceN ← subtract vals[2]! vals[1]!            -- 2(c+6d)
  let n := twiceN.extract 1 twiceN.size
  let threeD ← subtract n m
  let threeD := Bus.extend threeD (2*k+3)            -- 3d < 6*2^(2k)
  let (pin, d) ← allocRaw (2*k+1)
  modify fun s => { s with steps := s.steps.push (.divRemConst pin 0 (2*k+1) 3 threeD) }
  checkAdd (Bus.extend d threeD.size) (Bus.extend (shift d 1) threeD.size) threeD
  let c ← subtract (Bus.extend m (2*k+2)) threeD
  let b ← subtract (← subtract (Bus.extend vals[0]! (2*k+1)) c) d
  let s ← addShift b k a (3*k+2)
  let s ← addShift c (2*k) s (4*k+3)
  let s ← addShift d (3*k) s (5*k+3)
  addShift e (4*k) s (2*x.size)

def canonical (x : Bus) (prime := modulus) : BuildM Unit := do
  -- x < p iff adding 2^255-p has no carry out of bit 254.
  let test ← add (Bus.extend x 256) (Bus.const (2^255 - prime) 256)
  assertEq #[test[255]!] #[Form.zero]

private def select (b : Form) (x y : Bus) : BuildM Bus := do
  return (← swap b x y false).1

/-- Compute q*p using a reusable table of odd multiples of q for the low 126-bit
constant, then add the single high bit of p. Splitting balanced nibble ranges
keeps intermediate adders narrow. -/
private partial def constPart (table : Array Bus) (qBits c bits : Nat) : BuildM Bus := do
  if c == 0 then return #[]
  if c < 16 then
    let k := trailingZeros c
    return shift table[c >>> k]! k
  let k := 4 * ((bits+7)/8)
  let lo ← constPart table qBits (c % 2^k) k
  let hi ← constPart table qBits (c >>> k) (bits-k)
  if hi.isEmpty then return lo
  addShift hi k lo (qBits + c.log2 + 1)

def reduce (wide : Bus) (prime := modulus) (qBits := width) : BuildM Bus := do
  assert! qBits >= width && wide.size <= qBits + width
  let (qp, q) ← allocRaw qBits
  let (rp, remainderBits) ← allocRaw qBits
  modify fun s => { s with steps := s.steps.push (.divRemConst qp rp qBits prime wide) }
  let r := Bus.extend remainderBits width
  assertEq (remainderBits.extract width qBits) (Bus.const 0 (qBits-width))
  let mut table := Array.replicate 16 (#[] : Bus)
  table := table.set! 1 q
  for d in #[3,5,7,9,11,13,15] do
    let k := trailingZeros (d-1)
    let v ← addShift table[(d-1) >>> k]! k q (qBits + d.log2 + 1)
    table := table.set! d v
  let low ← constPart table qBits (prime - 2^254) 128
  let low ← add (Bus.extend low (low.size+1)) (Bus.extend r (low.size+1))
  let rhs ← addShift q 254 low (qBits + width)
  -- The canonical remainder and qBits-bit quotient give q*p+r < 2^(qBits+255).
  assertEq (Bus.extend wide rhs.size) rhs
  canonical r prime
  return r

private def mulName (square : Bool) := if square then "pallasSquare" else "pallasMul"

private def mulDef (square : Bool) (cutoff : Nat) : ChipDef := build (mulName square) 0 do
  let inp ← inputs (if square then width else 2*width)
  let x := inp.extract 0 width
  let y := if square then x else inp.extract width inp.size
  let product ← if cutoff < width then toomProduct x y square cutoff
    else schoolbook x y square
  reduce product

/-- Include these definitions when calling the matching field operation in a larger circuit. -/
def fieldFrames (square : Bool) (cutoff := 16) : Array ChipDef := Id.run do
  let cutoff := max 4 cutoff
  let mut defs := #[mulDef square cutoff]
  if square && cutoff < width then
    let k := (width+2)/3
    for bits in #[k,evalWidth k 0,evalWidth k 1,evalWidth k 2] do
      defs := defs.push (squareFrame bits cutoff)
  return defs

/-- Multiply two canonical 255-bit Pallas base-field elements. -/
def mul (x y : Bus) := call (mulName false) (ArgBus.ofBus (x ++ y)) width false

/-- Square one canonical 255-bit Pallas base-field element. -/
def sq (x : Bus) := call (mulName true) (ArgBus.ofBus x) width false

/-- x+y is at most 2p-2. The high bit of sum+2^256-p selects the single reduction. -/
def plus (x y : Bus) : BuildM Bus := do
  let s ← add (Bus.extend x 256) (Bus.extend y 256)
  let d ← add (Bus.extend s 257) (Bus.const (2^256-modulus) 257)
  select d[256]! (Bus.extend s width) (Bus.extend d width)

def minus (x y : Bus) : BuildM Bus := do
  let d ← subtract (Bus.extend x 256) (Bus.extend y 256)
  -- Underflow means the low 255 bits represent x-y modulo 2^255.
  let correction := (Bus.const modulus width).map fun f => if f.isEmpty then Form.zero else d[255]!
  add (Bus.extend d width) correction

private def infinity (x y : Bus) : BuildM Form := do
  return Form.inv (← anyBit (x ++ y))

/-- Canonical 255-bit little-endian values are the frame ABI. Implementations own
conversion to their arithmetic representation and constrain both sides of each operation. -/
structure Backend where
  frames : Array ChipDef
  checkBase : Bus → BuildM Unit
  plus : Bus → Bus → BuildM Bus
  minus : Bus → Bus → BuildM Bus
  mul : Bus → Bus → BuildM Bus
  sq : Bus → BuildM Bus
  slope : Bus → Bus → BuildM Bus
  reduceBase : Bus → BuildM Bus
  reduceScalar : Bus → BuildM Bus
  /-- A frame of this name that maps its 255-bit inputs to the canonical values
  of the given rows of public coefficients, if the backend has one cheaper than
  a multiplication per coefficient. -/
  linear : Option (String → Array (Array Nat) → ChipDef) := none
  /-- One frame for `(w, k) ↦ N (S(w₀+k₀), w₁+k₁, w₂+k₂)` with S(x) = x⁵, given
  its name and a public matrix N that has a row starting with one. -/
  powerRound : Option (String → Array (Array Nat) → ChipDef) := none
  /-- A square of 255 consecutive pins inside the calling frame, for a frame
  small enough to share the square's slot. Defaults to `sq`. -/
  squareHere : Bus → BuildM Bus := sq

def scalarModulus := 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001

private def slopeHint (num den : Bus) : BuildM Bus := do
  let (sp, slope) ← allocRaw width
  modify fun s => { s with steps := s.steps.push (.fieldQuotient sp width modulus num den) }
  canonical slope
  return slope

def binaryBackend (cutoff := 16) : Backend :=
  { frames := fieldFrames false cutoff ++ fieldFrames true cutoff
    checkBase := fun x => canonical x
    plus, minus, mul, sq, slope := slopeHint
    reduceBase := fun x => reduce x modulus 258
    reduceScalar := fun x => reduce x scalarModulus 258 }

def validate (ops : Backend) (x y : Bus) (inf : Form) : BuildM Bus := do
  let xx ← ops.sq x
  let rhs ← ops.plus (← ops.mul xx x) (Bus.const 5 width)
  eqIf (Form.inv inf) (← ops.sq y) rhs
  return xx

/-- The caller establishes two canonical curve points (identity = (0,0)) and xx = x².
All exceptional cases work with the same frame, including a vertical tangent. -/
def pointDef (ops : Backend) : ChipDef := build "pallasAddValidated" 0 do
  let inp ← inputs (5*width)
  let x := Bus.slice inp 0 width
  let y := Bus.slice inp width width
  let u := Bus.slice inp (2*width) width
  let v := Bus.slice inp (3*width) width
  let o ← infinity x y
  let t ← infinity u v
  let xx := Bus.slice inp (4*width) width
  let sameX := Form.inv (← anyBit (Bus.xor x u))
  let sameY := Form.inv (← anyBit (Bus.xor y v))
  let vertical ← product sameX (Form.inv (← product sameY (← anyBit y)))
  let active ← allBits #[Form.inv o, Form.inv t, Form.inv vertical]
  let num ← select sameX (← ops.minus v y) (← ops.plus xx (← ops.plus xx xx))
  let den ← select sameX (← ops.minus u x) (← ops.plus y y)
  let slope ← ops.slope num den
  eqIf active (← ops.mul slope den) num
  let rx ← ops.minus (← ops.minus (← ops.sq slope) x) u
  let ry ← ops.minus (← ops.mul slope (← ops.minus x rx)) y
  let finite ← select vertical (rx ++ ry) (Bus.const 0 (2*width))
  let left ← select t finite (x ++ y)
  select o left (u ++ v)

inductive Operation where | mul | square | point | chain deriving BEq

/-- Reuse the validated base and its x² for additions inside the relation.
The intermediate points are constrained outputs of the preceding group additions. -/
private def sumPoints (ops : Backend) (vals : Array Bus) (count : Nat) : BuildM Unit := do
  let base := vals[0]! ++ vals[1]!
  let xx ← validate ops vals[0]! vals[1]! (← infinity vals[0]! vals[1]!)
  let _ ← validate ops vals[2]! vals[3]! (← infinity vals[2]! vals[3]!)
  let mut acc := vals[2]! ++ vals[3]!
  for _ in [:count-1] do
    acc ← call "pallasAddValidated" (ArgBus.ofBus (base ++ acc ++ xx)) (2*width) false
  callInto "pallasAddValidated" (ArgBus.ofBus (base ++ acc ++ xx)) (vals[4]! ++ vals[5]!)

/-- Each public argument and the claimed result use four little-endian words per
field element; the unused high bit must be zero. -/
def frames (op : Operation) (cutoff := 16) : Array ChipDef := Id.run do
  let n := match op with | .mul => 3 | .square => 2 | .point | .chain => 6
  let root := build "pallasCheck" 0 do
    let inp ← inputs (256*n)
    let mut vals : Array Bus := #[]
    for i in [:n] do
      assertEq #[inp[256*i+255]!] #[Form.zero]
      let x := Bus.slice inp (256*i) width
      if i < (if n == 6 then 4 else n-1) then canonical x
      vals := vals.push x
    match op with
    | .mul => callInto (mulName false) (ArgBus.ofBus (vals[0]! ++ vals[1]!)) vals[2]!
    | .square => callInto (mulName true) (ArgBus.ofBus vals[0]!) vals[1]!
    | .point => sumPoints (binaryBackend cutoff) vals 1
    | .chain => sumPoints (binaryBackend cutoff) vals 8
    return #[]
  let mut defs := #[root]
  if op == .point || op == .chain then defs := defs.push (pointDef (binaryBackend cutoff))
  for square in #[false,true] do
    if (square && op != .mul) || (!square && op != .square) then
      defs := defs ++ fieldFrames square cutoff
  return defs

end Ironwood.R1CS.Circuit.Pallas
