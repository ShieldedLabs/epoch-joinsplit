import Circuit.Pallas

namespace Ironwood.R1CS.Circuit.JoinSplit
open BodyBuilder

abbrev Backend := Pallas.Backend
structure BaseValue where
  bits : Bus

structure Scalar where
  bits : Bus

def fieldBits := 255
def xCoord (p : Bus) := Bus.slice p 0 fieldBits
def yCoord (p : Bus) := Bus.slice p fieldBits fieldBits
def encoding (p : Bus) := xCoord p ++ #[(yCoord p)[0]!]
def BaseValue.encode (x : BaseValue) := Bus.extend x.bits 256
def Scalar.encode (x : Scalar) := Bus.extend x.bits 256

/-- The injective Orchard base-to-scalar conversion preserves the canonical bits
because the Pallas base modulus is smaller than its scalar modulus. -/
def BaseValue.asScalar (x : BaseValue) : Scalar := ⟨x.bits⟩

def invoke (name : String) (b : Bus) (n : Nat) := call name (ArgBus.ofBus b) n false

def addWithSquare (left right xx : Bus) :=
  invoke "pallasAddValidated" (left ++ right ++ xx) 510

def addPoints (ops : Backend) (left right : Bus) : BuildM Bus := do
  addWithSquare left right (← ops.sq (xCoord left))

/-- Decode affine witnesses. The all-zero pair denotes the identity. -/
def checkedPoint (ops : Backend) (raw : Bus) (allowIdentity : Bool) : BuildM Bus := do
  let x := Bus.slice raw 0 255
  let y := Bus.slice raw 256 255
  assertEq #[raw[255]!,raw[511]!] (Bus.const 0 2)
  ops.checkBase x
  ops.checkBase y
  let finite ← anyBit (x ++ y)
  if !allowIdentity then assertEq #[finite] #[Form.one]
  let _ ← Pallas.validate ops x y (Form.inv finite)
  return x ++ y

/-- For k private bits compute the 2^k equality indicators in numeric order.
For k >= 2 all final indicators have a single allocated pin in increasing order. -/
private def indicators (digit : Bus) : BuildM Bus := do
  let mut level := #[Form.one]
  for bit in digit.reverse do
    let mut next := #[]
    for parent in level do
      next := next.push (← product parent (Form.inv bit)) |>.push (← product parent bit)
    level := next
  return level

/-- Factor a ten-bit selector as two five-bit selectors. The products are
ordered by the original value, with the low half changing fastest. -/
private def splitIndicators (digit : Bus) : BuildM Bus := do
  assert! digit.size == 10
  let lo ← indicators (Bus.slice digit 0 5)
  let hi ← indicators (Bus.slice digit 5 5)
  let mut flags := #[]
  for h in hi do
    for l in lo do flags := flags.push (← product h l)
  return flags

private def lookup (digit : Bus) (table : Array Nat) (width : Nat) (splitDigit := false) : BuildM Bus := do
  assert! digit.size >= 2 && table.size == 2^digit.size
  let flags ← if splitDigit then splitIndicators digit else indicators digit
  let pins := flags.map fun f => f[0]!
  -- The input digits are distinct pins; final indicators are ordered singleton pins.
  assert! flags.all (fun f => f.size == 1) && (pins.toList.Pairwise (· < ·))
  let forms := (Array.range width).map fun b => Id.run do
    let mut terms := #[]
    for i in [:table.size] do
      if table[i]!.testBit b then terms := terms.push pins[i]!
    return terms
  materialize forms false

structure Parameters where
  s : Array Nat
  qIvk : Nat
  qNote : Nat
  fixedTables : Array (Array (Array Nat))
  rounds : Array Nat
  mds : Array Nat
  /-- `positions[j][m]` is [2^j]S[m]. Empty unless position tables are enabled. -/
  positions : Array (Array Nat) := #[]
  /-- Per Sinsemilla domain, [2^n]Q + [2^(n-1)]S[m] for its n chunks. -/
  starts : Array (Array Nat) := #[]
  deriving Inhabited

def loadParameters (path : System.FilePath) (windowBits := 4) : IO Parameters := do
  let bytes ← IO.FS.readBinFile path
  unless windowBits == 4 || windowBits == 8 do throw (IO.userError "unsupported fixed-base width")
  let windowsPerBase := (255+windowBits-1)/windowBits
  let entriesAt := fun w => 2^(min windowBits (255-w*windowBits))
  let count := 2048 + 4 + 4*((List.range windowsPerBase).map entriesAt).sum*3 + 64*3 + 9
  unless bytes.size == 32*count do throw (IO.userError "wrong JoinSplit parameter file length")
  let values := (Array.range count).map fun i => (Array.range 32).foldr
    (fun j n => n*256 + (bytes[32*i+j]!).toNat) 0
  unless values.all (· < Pallas.modulus) do throw (IO.userError "noncanonical public parameter")
  let point := fun i => values[i]! + (values[i+1]! <<< 255)
  let mut offset := 2052
  let mut fixedTables := #[]
  for _ in [:4] do
    let mut windows := #[]
    for w in [:windowsPerBase] do
      let entries := entriesAt w
      windows := windows.push ((Array.range entries).map fun i =>
        let j := offset + 3*i
        point j + (values[j+2]! <<< 510))
      offset := offset + 3*entries
    fixedTables := fixedTables.push windows
  return { s := (Array.range 1024).map (fun i => point (2*i)), qIvk := point 2048,
           qNote := point 2050, fixedTables, rounds := values.extract offset (offset+192),
           mds := values.extract (offset+192) count }

/-- This frame handles both identities, inverse points and ordinary chords.
It rejects finite equal inputs, so a caller that needs every pair must rule
them out. Its inputs must be curve points or the identity (0,0). -/
private def chordFrame (ops : Backend) := build "jsChord" 0 do
  let inputs ← inputs 1020
  let a := Bus.slice inputs 0 510
  let b := Bus.slice inputs 510 510
  let x := xCoord a
  let y := yCoord a
  let u := xCoord b
  let v := yCoord b
  -- A finite point with y=0 would have order two in the prime-order group.
  let finiteA ← anyBit y
  let finiteB ← anyBit v
  let finite ← product finiteA finiteB
  let distinctX ← anyBit (Bus.xor x u)
  let active ← product finite distinctX
  let sameX ← product finite (Form.inv distinctX)
  -- At the same x the only distinct finite y is p-y. Its canonical low
  -- bit is opposite because p is odd. This also rejects equal finite inputs.
  eqIf sameX #[Form.xor y[0]! v[0]!] #[Form.one]
  let num ← ops.minus v y
  let den ← ops.minus u x
  let slope ← ops.slope num den
  eqIf active (← ops.mul slope den) num
  -- The square shares this frame's slot when the backend has room for it.
  let rx ← ops.minus (← ops.minus (← ops.squareHere slope) x) u
  let ry ← ops.minus (← ops.mul slope (← ops.minus x rx)) y
  let finitePair := (← swap distinctX (Bus.const 0 510) (rx ++ ry) false).1
  let withB := (← swap finiteB a finitePair false).1
  return (← swap finiteA b withB false).1

/-- Compute 2A+T as (A+T)+A without the y-coordinate of A+T. The caller
supplies a curve point T and its cached tangent numerator 3x_T². A is a curve point or the identity (0,0). With a finite table entry, A = O gives T; A = -T gives A; A = T
uses the tangent slope; 2A = -T gives O. Otherwise both chords have nonzero
denominators, so the checked slopes are unique. Both slopes lie on lines
through A, so R = A+T satisfies y_R = l1(x_A-x_R)-y_A, and the slope of R+A
satisfies (l1+l2)(x_A-x_R) = 2y_A. The four-way table can also return O.
In that case the same two squares and final multiplication compute the tangent
double of A, with the first square supplying x_A². -/
private def doubleAddFrame (ops : Backend) := build "jsDoubleAdd" 0 do
  let inputs ← inputs 1275
  let x := Bus.slice inputs 0 255
  let y := Bus.slice inputs 255 255
  let u := Bus.slice inputs 510 255
  let v := Bus.slice inputs 765 255
  let tt := Bus.slice inputs 1020 255
  -- A finite point with y=0 would have order two in the prime-order group.
  let finite ← anyBit y
  let finiteT ← anyBit v
  let atIdentity := fun (ordinary doubling : Bus) =>
    select finiteT doubling ordinary
  let sameX := Form.inv (← anyBit (Bus.xor x u))
  let sameY := Form.inv (← anyBit (Bus.xor y v))
  let vertical ← product finiteT (← product sameX (Form.inv sameY))
  let active ← product finite (Form.inv vertical)
  let deltaY ← ops.minus v y
  let num ← select sameX deltaY tt
  let den ← select sameX (← ops.minus u x) (← ops.plus y y)
  let first ← ops.slope num den
  eqIf (← product finiteT active) (← ops.mul first den) num
  let sq ← ops.squareHere (← atIdentity first x)
  let rx ← atIdentity (← ops.minus (← ops.minus sq x) u) x
  let sameR ← product finiteT (Form.inv (← anyBit (Bus.xor rx x)))
  let tangentActive ← product active (Form.inv sameR)
  let twoY ← ops.plus y y
  let gap ← ops.minus x rx
  -- For T = O, R = A. Check the tangent slope using 2y·l = 3x².
  let num₂ ← atIdentity twoY (← ops.plus sq (← ops.plus sq sq))
  let den₂ ← atIdentity gap twoY
  let sum ← ops.slope num₂ den₂
  eqIf tangentActive (← ops.mul sum den₂) num₂
  let second ← ops.minus sum (← atIdentity first (Bus.const 0 255))
  let ox ← ops.minus (← ops.minus (← ops.squareHere second) rx) x
  let oy ← ops.minus (← ops.mul second (← ops.minus x ox)) y
  let generic ← select sameR (ox ++ oy) (Bus.const 0 510)
  let withVertical ← select vertical generic (x ++ y)
  select finite (u ++ v) withVertical
where
  select (b : Form) (x y : Bus) : BuildM Bus := do return (← swap b x y false).1

/-! Sinsemilla with one table per chunk position.

The hash folds `acc ← (acc + S[m_i]) + acc` over n chunks from Q. Every step
is a group addition, so the result is [2^n]Q + Σ_i [2^(n-1-i)]S[m_i]
(`Positional.hash_eq_sum`). With the public tables U_j[m] = [2^j]S[m] each
chunk costs one addition of a selected table entry instead of 2A+S. The first
chunk of a domain selects from [2^n]Q + U_(n-1), which starts the sum. -/
namespace Positional

/-- The Sinsemilla recurrence in an additive structure. -/
def hash {G : Type} [Add G] (q : G) : List G → G
  | [] => q
  | s :: ss => hash (q + s + q) ss

/-- [2^j]x by repeated doubling. -/
def twice {G : Type} [Add G] (x : G) : Nat → G
  | 0 => x
  | j+1 => twice (x + x) j

/-- Add [2^(n-1-i)]s_i for each remaining chunk. -/
def sum {G : Type} [Add G] (acc : G) : List G → G
  | [] => acc
  | s :: ss => sum (acc + twice s ss.length) ss

theorem twice_add {G : Type} [Add G] (comm : ∀ a b : G, a + b = b + a)
    (assoc : ∀ a b c : G, a + b + c = a + (b + c)) (x y : G) :
    ∀ j, twice (x + y) j = twice x j + twice y j
  | 0 => rfl
  | j+1 => by
    show twice (x + y + (x + y)) j = twice (x + x) j + twice (y + y) j
    rw [← twice_add comm assoc (x + x) (y + y) j]
    congr 1
    rw [assoc x y, ← assoc y x, comm y x, assoc x y, ← assoc x x]

/-- With commutative and associative addition, the recurrence from q over n
chunks equals [2^n]q plus the positional sum. -/
theorem hash_eq_sum {G : Type} [Add G] (comm : ∀ a b : G, a + b = b + a)
    (assoc : ∀ a b c : G, a + b + c = a + (b + c)) :
    ∀ (ss : List G) (q : G), hash q ss = sum (twice q ss.length) ss
  | [], _ => rfl
  | s :: ss, q => by
    show hash (q + s + q) ss = sum (twice (q + q) ss.length + twice s ss.length) ss
    rw [hash_eq_sum comm assoc ss, ← twice_add comm assoc]
    congr 2
    rw [assoc q s, comm s q, ← assoc q q]

private def p := Pallas.modulus
private def px (point : Nat) := point % 2^255
private def py (point : Nat) := point >>> 255

/-- A canonical finite point of y² = x³ + 5. The curve has odd prime order, so
no such point has y = 0. -/
def onCurve (point : Nat) : Bool :=
  let (x, y) := (px point, py point)
  x < p && y < p && y != 0 && y*y % p == (x*x % p * x + 5) % p

private def inverse (x : Nat) : Nat := Id.run do
  let mut result := 1
  let mut base := x % p
  for i in [:255] do
    if (p-2).testBit i then result := result * base % p
    base := base * base % p
  return result

/-- Invert nonzero residues with one exponentiation. -/
private def inverses (xs : Array Nat) : Array Nat := Id.run do
  let mut before := #[]
  let mut acc := 1
  for x in xs do
    before := before.push acc
    acc := acc * x % p
  let mut inv := inverse acc
  let mut out := Array.replicate xs.size 0
  for i in (Array.range xs.size).reverse do
    out := out.set! i (inv * before[i]! % p)
    inv := inv * xs[i]! % p
  return out

/-- The third point of the line with this slope through (x, y) and a point with
x-coordinate u, reflected. -/
private def through (slope x y u : Nat) : Nat :=
  let rx := (slope*slope + 2*p - x - u) % p
  rx + (((slope*((x + p - rx) % p) + p - y) % p) <<< 255)

/-- Double finite points. -/
def doubles (points : Array Nat) : Array Nat :=
  let inv := inverses (points.map fun a => 2 * py a % p)
  points.mapIdx fun i a => through (3 * (px a * px a % p) % p * inv[i]! % p) (px a) (py a) (px a)

/-- Add the finite point q to finite points with other x-coordinates. -/
def sums (q : Nat) (points : Array Nat) : Array Nat :=
  let inv := inverses (points.map fun a => (px a + p - px q) % p)
  points.mapIdx fun i a => through ((py a + p - py q) % p * inv[i]! % p) (px q) (py q) (px a)

def startNames := #["jsSinsemillaStartIvk", "jsSinsemillaStartNote"]
def chunkCounts := #[51, 109]
def tableName (j : Nat) := s!"jsSinsemillaTable{j}"

end Positional

/-- Derive the position tables from S and the two domain points. Every input and
every entry must be a canonical finite curve point, and the chords that build
the start tables must have distinct x-coordinates. Both additions of the folded
first digit must be defined for every generator. -/
def Parameters.withPositions (params : Parameters) : Except String Parameters := do
  let most := Positional.chunkCounts.foldl max 0
  let mut tables := #[params.s]
  for _ in [1:most] do tables := tables.push (Positional.doubles tables.back!)
  let mut starts := #[]
  for (q, n) in #[params.qIvk, params.qNote].zip Positional.chunkCounts do
    unless params.s.all (fun s => s % 2^255 != q % 2^255) do
      throw "undefined first sequential Sinsemilla addition"
    let mut top := #[q]
    for _ in [:n] do top := Positional.doubles top
    let first := tables[n-1]!
    unless Positional.onCurve q && first.all (fun a => a % 2^255 != top[0]! % 2^255) do
      throw "Sinsemilla start table meets an exceptional addition"
    starts := starts.push (Positional.sums top[0]! first)
  unless (tables ++ starts).all (fun table => table.size == 1024 && table.all Positional.onCurve) do
    throw "Sinsemilla position table entry is not a finite curve point"
  return { params with positions := tables, starts }

/-- For each remaining digit the positional accumulator P and table entry T
represent scaled 2A and S. The sequential additions (A+S)+A are defined iff
P is finite, x(P) differs from x(2T), and P ≠ -T. When P=T, select the
cached 2T. The two table inputs must be selected by the same digit. -/
def positionalStep (ops : Backend) := build "jsPositional" 0 do
  let b ← inputs 1530
  let p := Bus.slice b 0 510
  let t := Bus.slice b 510 510
  let twice := Bus.slice b 1020 510
  let x := xCoord p
  let y := yCoord p
  let u := xCoord t
  let v := yCoord t
  let different ← anyBit (Bus.xor x u)
  assertEq #[← anyBit y] #[Form.one]
  assertEq #[← anyBit (Bus.xor x (xCoord twice))] #[Form.one]
  eqIf (Form.inv different) #[y[0]!] #[v[0]!]
  let num ← ops.minus v y
  let den ← ops.minus u x
  let slope ← ops.slope num den
  eqIf different (← ops.mul slope den) num
  let rx ← ops.minus (← ops.minus (← ops.squareHere slope) x) u
  let ry ← ops.minus (← ops.mul slope (← ops.minus x rx)) y
  return (← swap different twice (rx ++ ry) false).1

private def tableFrame (name : String) (table : Array Nat) (splitDigit := false) := build name 0 do
  lookup (← inputs 10) table 510 splitDigit

def positionFrames (params : Parameters) : Array ChipDef :=
  params.positions.mapIdx (fun j table => tableFrame (Positional.tableName j) table true) ++
    params.starts.mapIdx fun d table => tableFrame Positional.startNames[d]! table

/-- Forward intermediate outputs directly. Only the last result occupies
pins in the caller. The adjacent lookup supplies 2T without a second set
of constants for each digit. -/
def sequentialHash (domain : Nat) (msg : Bus) : BuildM Bus := do
  let n := (msg.size+9)/10
  assert! n == Positional.chunkCounts[domain]! && n > 1
  let digit := fun i => ArgBus.ofBus (Bus.extend (Bus.slice msg (10*i) 10) 10)
  let mut acc ← callArg Positional.startNames[domain]! (digit 0) 510
  for i in [1:n] do
    let d := digit i
    let t ← callArg (Positional.tableName (n-1-i)) d 510
    let twice ← callArg (Positional.tableName (n-i)) d 510
    let args := acc ++ t ++ twice
    if i+1=n then return ← call "jsPositional" args 510 false
    acc ← callArg "jsPositional" args 510
  panic! "missing sequential hash result"

inductive FixedBase | spend | ivk | note | nf deriving Repr

def fixedName : FixedBase → String
  | .spend => "jsFixedSpend"
  | .ivk => "jsFixedIvk"
  | .note => "jsFixedNote"
  | .nf => "jsFixedNullifier"

private def fixedFrame (g : FixedBase) (windows : Array (Array Nat)) := build (fixedName g) 0 do
  let scalar ← inputs 255
  let mut acc := Bus.const 0 510
  let width := windows[0]!.size.log2
  for w in [:windows.size] do
    let digit := Bus.slice scalar (width*w) width
    -- Before the final wide window, a nonzero selected multiple is greater
    -- than the lower-window prefix; both integer coefficients are < 2^248.
    -- Equal finite points are impossible. Keep the complete final addition
    -- so the frame accepts every 255-bit scalar encoding.
    let chord := width == 8 && w+1 < windows.size
    let selected ← lookup digit windows[w]! (if chord then 510 else 765)
    let p := Bus.slice selected 0 510
    acc ← if w == 0 then pure p
      else if chord then invoke "jsChord" (p ++ acc) 510
      else addWithSquare p acc (Bus.slice selected 510 255)
  return acc

def fixedMul (g : FixedBase) (k : Scalar) := invoke (fixedName g) k.bits 510

/-- Pallas has the endomorphism (x,y) ↦ (ζx,y), which multiplies every point by λ. -/
def zeta : Nat := 0x12ccca834acdba712caad5dc57aab1b01d1f8bd237ad31491dad5ebdfdfe4ab9
def lambda : Nat := 0x6819a58283e528e511db4d81cf70f5a0fed467d47c033af2aa9d2e050aa0e4f

/-- π = A - Bω has norm q in Z[ω], and ω ↦ λ sends π to zero modulo q. The split
hint runs Euclid on (π, k). -/
private def latticeA : Nat := 98231058071186745657228807397848383489
private def latticeB : Nat := 98231058071100081932162823354453065728

theorem lattice_basis :
    latticeA ^ 2 + latticeA * latticeB + latticeB ^ 2 = Pallas.scalarModulus ∧
    ((latticeA : Int) - latticeB * lambda) % Pallas.scalarModulus = 0 ∧
    (lambda ^ 2 + lambda + 1) % Pallas.scalarModulus = 0 := by
  decide

/-- Signed binary digits per sub-scalar of the four-way split. -/
def quarterDigits := 65

/-! Soundness of the four-way split. The frames below check, for a hinted curve
point Q and hinted integers w₁..w₄ in [-2^65, 2^65),

  w₁ + λw₂ ≡ k(w₃ + λw₄) (mod q)   and   [w₁]P + [w₂]φ(P) = [w₃]Q + [w₄]φ(Q).

The curve has prime order q, so Q = [t]P, and the two relations give
(k - t)(w₃ + λw₄) ≡ 0. `Split.ne_zero` shows that w₃ + λw₄ is invertible unless
w₃ = w₄ = 0, which the split frame excludes with `Split.zero_iff`. -/
namespace Split

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem sq_pos (x : Int) (h : x ≠ 0) : 0 < x * x := by
  rcases Int.lt_or_gt_of_ne h with h | h
  · exact Int.mul_pos_of_neg_of_neg h h
  · exact Int.mul_pos h h

/-- The norm form of Z[ω] factors through a + bl whenever l² + l + 1 vanishes. -/
theorem norm_factor (a b l : Int) :
    a * a - a * b + b * b = (a + b * l) * (a - b - b * l) + b * b * (l * l + l + 1) := by
  grind

theorem norm_pos (a b : Int) (h : ¬(a = 0 ∧ b = 0)) : 0 < a * a - a * b + b * b := by
  have e : 4 * (a * a - a * b + b * b) = (2 * a - b) * (2 * a - b) + 3 * (b * b) := by grind
  have h1 := sq_nonneg (2 * a - b)
  have h2 := sq_nonneg b
  by_cases hb : b = 0
  · have ha : a ≠ 0 := fun ha => h ⟨ha, hb⟩
    have := sq_pos a ha
    subst hb
    simp at *
    omega
  · have := sq_pos b hb
    omega

theorem norm_le (a b c : Int) (ha : -c ≤ a ∧ a ≤ c) (hb : -c ≤ b ∧ b ≤ c) :
    a * a - a * b + b * b ≤ 3 * (c * c) := by
  have e1 : (c - a) * (c + a) = c * c - a * a := by grind
  have e2 : (c - b) * (c + b) = c * c - b * b := by grind
  have e3 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by grind
  have h1 := Int.mul_nonneg (by omega : 0 ≤ c - a) (by omega : 0 ≤ c + a)
  have h2 := Int.mul_nonneg (by omega : 0 ≤ c - b) (by omega : 0 ≤ c + b)
  have h3 := sq_nonneg (a + b)
  omega

/-- No nonzero pair in the sub-scalar range maps to zero: q divides the norm
a² - ab + b², which is positive and below q. -/
theorem ne_zero (a b : Int) (ha : -2^65 ≤ a ∧ a ≤ 2^65) (hb : -2^65 ≤ b ∧ b ≤ 2^65)
    (hab : ¬(a = 0 ∧ b = 0)) : (a + b * lambda) % Pallas.scalarModulus ≠ 0 := by
  intro h
  have hroot : ((Pallas.scalarModulus : Nat) : Int) ∣ (lambda : Int) * lambda + lambda + 1 :=
    Int.dvd_of_emod_eq_zero (by decide)
  have hdvd : ((Pallas.scalarModulus : Nat) : Int) ∣ a * a - a * b + b * b := by
    rw [norm_factor a b lambda]
    exact Int.dvd_add (Int.dvd_trans (Int.dvd_of_emod_eq_zero h) (Int.dvd_mul_right _ _))
      (Int.dvd_trans hroot (Int.dvd_mul_left _ _))
  have hpos := norm_pos a b hab
  have hle := norm_le a b (2^65) ha hb
  have hq := Int.le_of_dvd hpos hdvd
  have : (3 : Int) * (2^65 * 2^65) < ((Pallas.scalarModulus : Nat) : Int) := by decide
  omega

/-- A sub-scalar is w = 2E - (2^65 - 1) - e for a 65-bit E and a bit e. -/
def value (E e : Nat) : Int := 2 * E - (2^quarterDigits - 1) - e

theorem value_range (E e : Nat) (hE : E < 2^65) (he : e ≤ 1) :
    -2^65 ≤ value E e ∧ value E e ≤ 2^65 := by
  simp only [value, quarterDigits]
  omega

/-- Zero has the single encoding the frame tests for: e set, top bit of E set,
all lower bits clear. -/
theorem zero_iff (E e : Nat) (he : e ≤ 1) : value E e = 0 ↔ e = 1 ∧ E = 2^64 := by
  simp only [value, quarterDigits]
  omega

/-- The encoding is injective, so the scalar check and the point check read the
same integer from the shared bits. -/
theorem value_inj (E e E' e' : Nat) (he : e ≤ 1) (he' : e' ≤ 1)
    (h : value E e = value E' e') : E = E' ∧ e = e' := by
  simp only [value] at h
  omega

/-- The two sides the frame reduces modulo q differ by the split relation, with
m standing for λk. Each side is a sum of nonnegative terms. -/
theorem sides (k m l c : Int) (E₁ e₁ E₂ e₂ E₃ e₃ E₄ e₄ : Int) :
    (2 * E₁ + 2 * l * E₂ + k * (c + 1) + e₃ * k + m * (c + 1) + e₄ * m)
      - (c * (1 + l) + e₁ + e₂ * l + k + m + 2 * (k * E₃) + 2 * (m * E₄))
    = (2 * E₁ - c - e₁) + l * (2 * E₂ - c - e₂) - k * (2 * E₃ - c - e₃) - m * (2 * E₄ - c - e₄) := by
  grind

end Split

private def masked (c w : Nat) (bit : Form) : Bus :=
  (Bus.const c w).map fun f => if f.isEmpty then Form.zero else bit

/-- (hi << k) + lo with one adder above the copied low bits. -/
private def addShifted (hi : Bus) (k : Nat) (lo : Bus) : BuildM Bus := do
  if lo.size <= k then return Bus.extend lo k ++ hi
  let w := max hi.size (lo.size - k) + 1
  return lo.extract 0 k ++ (← add (Bus.extend hi w) (Bus.extend (lo.extract k lo.size) w))

private def addWide (x y : Bus) : BuildM Bus := do
  let w := max x.size y.size + 1
  add (Bus.extend x w) (Bus.extend y w)

private def shifted (x : Bus) (n : Nat) : Bus := Array.replicate n Form.zero ++ x

private def gated (bit : Form) (x : Bus) : BuildM Bus := x.mapM (product bit)

/-- c·x for a public constant c, with one adder per set bit of c. -/
private def constMul (c : Nat) (x : Bus) : BuildM Bus := do
  let mut acc : Bus := #[]
  for i in [:c.log2+1] do
    if c.testBit i then acc ← addShifted x i acc
  return acc

/-- x·y over the integers, with one gated copy of x and one adder per bit of y. -/
private def mulBits (x y : Bus) : BuildM Bus := do
  let mut acc : Bus := #[]
  for j in [:y.size] do
    acc ← addShifted (← gated y[j]! x) j acc
  return acc

/-- Split a 255-bit k four ways. The result holds (Eᵢ, eᵢ) for i = 1..4, where
wᵢ = 2Eᵢ - (2^65 - 1) - eᵢ. The frame constrains

  w₁ + λw₂ ≡ k(w₃ + λw₄) (mod q)   and   (w₃, w₄) ≠ (0, 0).

The congruence is checked as an equality of two canonical residues. Each side
is an exact integer sum of nonnegative terms (`Split.sides`), so nothing wraps.
The hint is unconstrained beyond these rows. -/
private def splitFrame := build "jsSplit" 0 do
  let k ← inputs 255
  let n := quarterDigits
  let q := Pallas.scalarModulus
  let (pin, out) ← allocRaw (4*(n+1))
  modify fun s => { s with steps := s.steps.push (Step.scalarSplit pin n q latticeA latticeB k) }
  let big := fun i => Bus.slice out (i*(n+1)) n
  let low := fun i => out[i*(n+1)+n]!
  let m ← Pallas.reduce (← constMul lambda k) q 255
  let mut twoLambdaE : Bus := #[]
  for i in [:n] do
    twoLambdaE ← addShifted (masked (2*lambda) 256 (big 1)[i]!) i twoLambdaE
  let mut pos := #[Form.zero] ++ big 0
  for term in #[twoLambdaE, shifted k n, ← gated (low 2) k, shifted m n, ← gated (low 3) m] do
    pos ← addWide pos term
  let offset := (2^n - 1) * (1 + lambda)
  let mut neg := Bus.const offset (offset.log2+1)
  for term in #[#[low 0], masked lambda 255 (low 1), k, m,
      #[Form.zero] ++ (← mulBits k (big 2)), #[Form.zero] ++ (← mulBits m (big 3))] do
    neg ← addWide neg term
  assertEq (← Pallas.reduce pos q 255) (← Pallas.reduce neg q 255)
  let mut zeros := #[]
  for i in #[2, 3] do
    let top ← product (low i) (big i)[n-1]!
    zeros := zeros.push (← product top (Form.inv (← anyBit (Bus.slice (big i) 0 (n-1)))))
  assertEq #[← product zeros[0]! zeros[1]!] #[Form.zero]
  return out

/-- Select d₁·X₁ + d₂·X₂ + d₃·X₃ + d₄·X₄ with every dᵢ = ±1 from one bit per
sub-scalar. The table holds the eight entries with d₁ = +1, indexed by
(d₂, d₃, d₄). A negative d₁ selects the negated entry for (-d₂, -d₃, -d₄).
Each entry carries its tangent numerator 3x², invariant under negation. Input bits: d₂, d₁, d₄, d₃. -/
private def glvDigitFrame (ops : Backend) := build "jsGlvDigit" 0 do
  let b ← inputs (4 + 8*765)
  let positive := b[1]!
  let flip := Form.inv positive
  let mut points := (Array.range 8).map fun i => Bus.slice b (4+765*i) 765
  for bit in #[Form.xor b[2]! flip, Form.xor b[3]! flip, Form.xor b[0]! flip] do
    let mut selected := #[]
    for i in [:points.size/2] do
      selected := selected.push (← swap bit points[2*i]! points[2*i+1]! false).1
    points := selected
  let p := points[0]!
  let y := Bus.slice p 255 255
  let y := (← swap positive (← ops.minus (Bus.const 0 255) y) y false).1
  return Bus.slice p 0 255 ++ y ++ Bus.slice p 510 255

private def negate (ops : Backend) (p : Bus) : BuildM Bus := do
  return xCoord p ++ (← ops.minus (Bus.const 0 255) (yCoord p))

private def endo (ops : Backend) (p : Bus) : BuildM Bus := do
  return (← ops.mul (Bus.const zeta 255) (xCoord p)) ++ yCoord p

/-- a·x + c·y for bits a, c, given x, y and x + y. -/
private def pick (a c : Form) (x y both : Bus) : BuildM Bus := do
  let only := (← swap a (Bus.const 0 x.size) x false).1
  let pair := (← swap a y both false).1
  return (← swap c only pair false).1

/-- Q = [k]P for a finite curve point P and a 255-bit k that is not a multiple
of q. Q is a hint. The frame checks that Q is a canonical point on the curve,
takes a four-way split of k from `jsSplit`, and checks

  [w₁]P + [w₂]φ(P) + [w₃]N + [w₄]φ(N) = O,   N = -Q.

With digits dᵢ = 2·bit - 1 the loop computes Σ (wᵢ + eᵢ)Xᵢ in 64 double-and-add
steps and compares it with Σ eᵢXᵢ. Every addition is complete, so the identity
holds exactly for any hint. A signed digit can select the identity, for
example when k = 1. The 2A+T frame then doubles the accumulator. -/
private def variableFrame (ops : Backend) := build "jsVariable" 0 do
  let b ← inputs 765
  let p := Bus.slice b 0 510
  let k := Bus.slice b 510 255
  let (pin, q) ← allocRaw 510
  modify fun s => { s with steps := s.steps.push (Step.pointMul pin fieldBits Pallas.modulus k p) }
  ops.checkBase (xCoord q)
  ops.checkBase (yCoord q)
  -- The identity (0,0) fails this unconditional curve equation.
  let nn ← Pallas.validate ops (xCoord q) (yCoord q) Form.zero
  let pp ← ops.sq (xCoord p)
  let n ← negate ops q
  let fp ← endo ops p
  let fn ← endo ops n
  let aPlus ← addWithSquare p fp pp
  let aMinus ← addWithSquare p (← negate ops fp) pp
  let bPlus ← addWithSquare n fn nn
  let bMinus ← addWithSquare n (← negate ops fn) nn
  let aaPlus ← ops.sq (xCoord aPlus)
  -- Entry (d₂, d₃, d₄) is (P + d₂φ(P)) + d₃(N + d₃d₄φ(N)), at index d₄ + 2d₃ + 4d₂ in bits.
  let lefts := #[(aMinus, ← ops.sq (xCoord aMinus)), (aPlus, aaPlus)]
  let rights := #[← negate ops bPlus, ← negate ops bMinus, bMinus, bPlus]
  let mut table := #[]
  for (a, aa) in lefts do
    for other in rights do
      let e ← addWithSquare a other aa
      let xx ← ops.sq (xCoord e)
      table := table ++ e ++ (← ops.plus xx (← ops.plus xx xx))
  let width := quarterDigits + 1
  let parts ← invoke "jsSplit" k (4*width)
  let big := fun i => Bus.slice parts (i*width) quarterDigits
  let low := fun i => parts[i*width+quarterDigits]!
  let digit := fun j =>
    invoke "jsGlvDigit" (#[(big 1)[j]!, (big 0)[j]!, (big 3)[j]!, (big 2)[j]!] ++ table) 765
  let mut acc := Bus.slice (← digit (quarterDigits-1)) 0 510
  for j in (Array.range (quarterDigits-1)).reverse do
    acc ← invoke "jsDoubleAdd" (acc ++ (← digit j)) 510
  let left ← pick (low 0) (low 1) (p ++ pp) (fp ++ (← ops.sq (xCoord fp))) (aPlus ++ aaPlus)
  let right ← pick (low 2) (low 3) n fn bPlus
  assertEq acc (← addWithSquare (Bus.slice left 0 510) right (Bus.slice left 510 255))
  return q

def groupFrames (ops : Backend) (params : Parameters) : Array ChipDef :=
  #[Pallas.pointDef ops, glvDigitFrame ops, splitFrame, variableFrame ops,
    chordFrame ops, doubleAddFrame ops] ++ positionFrames params ++ #[positionalStep ops] ++
    #[FixedBase.spend, .ivk, .note, .nf].mapIdx fun i g => fixedFrame g params.fixedTables[i]!

end Ironwood.R1CS.Circuit.JoinSplit
