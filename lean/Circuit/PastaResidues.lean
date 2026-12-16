import Circuit.Pallas

/-! Verify a canonical Pasta field product with fixed integer congruences.
Each auxiliary word represents an integer modulo 2^k - 1. Its carry out of bit
k-1 returns to bit zero. The quotient and three short residues per modulus are
untrusted private inputs. All remaining witness values follow ordinary builder steps. -/

namespace Ironwood.R1CS.Circuit.PastaResidues
open BodyBuilder

def widths : List Nat := List.range' 23 19

-- Both nonnegative sides of a product equation fit below this bound, even if
-- the private quotient is an arbitrary 255-bit integer.
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
theorem moduliCover : 2^510 < (widths.map (fun k => 2^k - 1)).foldl Nat.lcm 1 := by decide

def pallas : Nat := 2^254 + 45560315531419706090280762371685220353
def vesta : Nat := 2^254 + 45560315531506369815346746415080538113

private def chunks (x : Bus) (k : Nat) : Array Bus :=
  (Array.range ((x.size+k-1)/k)).map fun j => Bus.extend (Bus.slice x (j*k) k) k

/-- A full adder's carry is x when x=y, otherwise it is z. Allocate that bit
directly so subsequent carry inputs stay sparse. The sum is an affine form. -/
private def majority (x y z : Form) : BuildM Form := do
  if x == y then return x
  if y == z then return y
  if x == z then return x
  if z.isEmpty then return ← product x y
  if z == Form.one then return Form.inv (← product (Form.inv x) (Form.inv y))
  -- The mux relation references x on all three sides. Put the sparsest
  -- form there, and the shorter remaining form in its selector.
  let (x,y) := if x.size <= y.size then (x,y) else (y,x)
  let (y,z) := if y.size <= z.size then (y,z) else (z,y)
  let (x,y) := if x.size <= y.size then (x,y) else (y,x)
  let (left, _) ← swap (Form.xor x y) #[x] #[z] false
  return left[0]!

private def compress (x y z : Bus) : BuildM (Bus × Bus) := do
  let mut carry := #[]
  for i in [:x.size] do
    carry := carry.push (← majority x[i]! y[i]! z[i]!)
  return (Bus.xor (Bus.xor x y) z, Bus.rotR carry (x.size-1))

private def checkCircularPair (x y result : Bus) : BuildM Unit := do
  let carries := Bus.xor (Bus.xor x y) result
  for i in [:result.size] do
    emitGate (Form.xor x[i]! y[i]!) (Form.xor y[i]! result[i]!)
      (Form.xor x[i]! carries[(i+1)%result.size]!)

/-- Reduce three words to two at a time, in balanced layers. Check the final
sum with a circular carry at every bit. A carry into a bit is determined by
the two input bits and the claimed sum bit, so it needs no witness pin. -/
private def checkSum (terms : Array Bus) (result : Bus) : BuildM Unit := do
  assert! terms.size >= 2
  let mut layer := terms
  while layer.size > 2 do
    let mut next := #[]
    let mut i := 0
    while i+2 < layer.size do
      let (s,c) ← compress layer[i]! layer[i+1]! layer[i+2]!
      next := (next.push s).push c
      i := i+3
    layer := next ++ layer.extract i layer.size
  checkCircularPair layer[0]! layer[1]! result

/-- Add -p times q using signed binary digits of p mod m. Rotation multiplies
by a power of two and one's complement negates modulo m. -/
private def subtractMultiple (terms : Array Bus) (q : Bus) (p : Nat) : Array Bus := Id.run do
  let k := q.size
  let mut n := p % (2^k-1)
  let mut shift := 0
  let mut out := terms
  while n > 0 do
    if n % 2 == 1 then
      let rotated := Bus.rotR q (k - shift%k)
      if n % 4 == 3 then
        out := out.push rotated
        n := n+1
      else
        out := out.push (Bus.inv rotated)
        n := n-1
    n := n/2
    shift := shift+1
  return out

/-- Radix-4 Booth digit j is lo + mid - 2*hi. For even k, wrap the low
neighbor of digit zero since 2^k = 1 modulo m. For odd k, use zero extension
at both ends. A negative digit complements the selected word. This also gives
a valid representation of zero for the 111 digit. -/
private def boothTerms (x y : Bus) : BuildM (Array Bus) := do
  let k := x.size
  let zero := Bus.const 0 k
  let mut terms := #[]
  for j in [:(k+1)/2] do
    let i := 2*j
    let lo := if i > 0 then y[i-1]! else if k%2 == 0 then y[k-1]! else Form.zero
    let mid := y[i]!
    let hi := y[i+1]?.getD Form.zero
    let one := Form.xor mid lo
    let two ← product (Form.inv one) (Form.xor mid hi)
    -- Select contiguous words before rotating. Each selection writes its k
    -- witness bits in one mux step with the same k scalar constraints.
    let single := (← swap one zero x false).1
    let doubleWord := Bus.rotR (← swap two zero x false).1 (k-1)
    let digit := (Bus.xor single doubleWord).map (Form.xor hi)
    terms := terms.push (Bus.rotR digit (k-i))
  return terms

private def checkResidue (p k : Nat) (a b q r ar br qr : Bus) : BuildM Unit := do
  checkSum (chunks a k) ar
  checkSum (chunks b k) br
  checkSum (chunks q k) qr
  let mut terms ← boothTerms ar br
  terms := subtractMultiple terms qr p
  terms := terms ++ (chunks r k).map Bus.inv
  -- No k in 23..41 divides 255. Complementing the zero-padded top chunk of r
  -- contributes a one, so a zero residue always admits the all-ones result.
  checkSum terms (Array.replicate k Form.one)

/-- Scan from low to high, maintaining whether the prefix is below the same
prefix of the public prime. Each new bit either overrides or preserves it. -/
private def canonical (x : Bus) (p : Nat) : BuildM Unit := do
  let mut less := Form.zero
  for i in [:x.size] do
    let bit := x[i]!
    if p.testBit i then less := Form.inv (← product bit (Form.inv less))
    else less ← product (Form.inv bit) less
  assertEq #[less] #[Form.one]

/-- Public inputs are a,b,r in 256-bit slots. The byte-packed private input
contains q (255 bits), followed by the k-bit residues of a,b,q for each k. -/
def frame (p : Nat) : ChipDef := build "pastaResidueMul" 0 do
  let inputs ← inputs 768
  let vals := (Array.range 3).map fun i => Bus.slice inputs (256*i) 255
  for i in [:3] do
    assertEq #[inputs[256*i+255]!] #[Form.zero]
    canonical vals[i]! p
  let bits := 255 + 3*widths.sum
  let hints ← priv (8*((bits+7)/8)) false
  assertEq (hints.extract bits hints.size) (Bus.const 0 (hints.size-bits))
  let q := Bus.slice hints 0 255
  let mut off := 255
  for k in widths do
    checkResidue p k vals[0]! vals[1]! q vals[2]!
      (Bus.slice hints off k) (Bus.slice hints (off+k) k) (Bus.slice hints (off+2*k) k)
    off := off + 3*k
  return #[]

private def folded (x : Bus) (k : Nat) : BuildM Bus := do
  let (pin,r) ← allocRaw k
  let start := x[0]![0]!
  assert! (Array.range x.size).all fun i => x[i]! == Form.pin (start+i)
  modify fun s => {s with steps := s.steps.push (.mersenneFold pin start x.size k)}
  checkSum (chunks x k) r
  return r

/-! Signed-digit residue products.

A product `x*y` normally needs one AND per bit pair before compression. With
digits `1-2y_j` in `{-1,+1}`, the partial product `(1-2y_j)*2^j*x` is the word
`2^j*x` with every bit XORed with `y_j`, an affine form, plus a public
correction. Modulo `2^k-1` the correction vanishes and
`sum_j (1-2y_j)*2^j*x = (2^k-1)x - 2xy` is congruent to `-2xy`, so a k-by-k
residue product costs only the compression of k affine words.

Moduli come in three kinds: `2^w` (the low check), `2^k-1` (cyclic: weight
`2^k` returns to column zero) and `2^n+1` (negacyclic: it returns negated). A
pair `2^j-1`, `2^j+1` shares one fold of each operand to `2j` bits, then
splits it, so a fold serves `2j` bits of coverage at the product cost of two
j-bit leaves instead of one 2j-bit leaf. -/

inductive Wrap where
  | trunc | cyclic | nega
  deriving BEq, Inhabited

/-- Summands of one congruence: affine bits per column and a public constant. -/
structure Acc where
  cols : Array Bus
  const : Int := 0
  width : Nat
  mode : Wrap
  deriving Inhabited

namespace Acc

def new (width : Nat) (mode : Wrap) : Acc := {cols := Array.replicate width #[], width, mode}

def modulus (acc : Acc) : Int :=
  match acc.mode with
  | .trunc => 2^acc.width
  | .cyclic => 2^acc.width - 1
  | .nega => 2^acc.width + 1

/-- Column and sign of the weight `2^pos`, or none if truncated away. -/
def place (acc : Acc) (pos : Nat) : Option (Nat × Bool) :=
  match acc.mode with
  | .trunc => if pos < acc.width then some (pos, false) else none
  | .cyclic => some (pos % acc.width, false)
  | .nega => some (pos % acc.width, (pos / acc.width) % 2 == 1)

/-- Add the form f at column c with weight `2^c`. -/
def push (acc : Acc) (f : Form) (c : Nat) : Acc :=
  if f.isEmpty then acc
  else if f == Form.one then {acc with const := acc.const + 2^c}
  else {acc with cols := acc.cols.modify c (·.push f)}

/-- Add `±f * 2^pos`. A negative bit is `-f = (1-f) - 1`. -/
def bit (acc : Acc) (f : Form) (pos : Nat) (neg := false) : Acc :=
  if f.isEmpty then acc
  else match acc.place pos with
    | none => acc
    | some (c, s) =>
      if neg != s then {acc.push (Form.inv f) c with const := acc.const - 2^c} else acc.push f c

def word (acc : Acc) (w : Bus) (shift : Nat) (neg := false) : Acc := Id.run do
  let mut acc := acc
  for i in [:w.size] do acc := acc.bit w[i]! (shift+i) neg
  return acc

def keepCarry (acc : Acc) (i : Nat) : Bool :=
  acc.mode != .trunc || i+1 < acc.width

/-- Schedule the same triple number across adjacent columns so the operands
share word offsets. Read exclusively from the previous layer, including at
cyclic and negacyclic wraps. The builder and certificate replay supply their
own carry operations. The latter also records dropped high carries. -/
def compressLayer {m : Type → Type} [Monad m] (acc : Acc)
    (carry : Nat → Form → Form → Form → m (Option Form)) : m Acc := do
  let k := acc.width
  let triples := acc.cols.map (·.size / 3)
  let mut next := {acc with cols := Array.replicate k #[]}
  for t in [:triples.foldl max 0] do
    for i in [:k] do
      if t < triples[i]! then
        let col := acc.cols[i]!
        let x := col[3*t]!
        let y := col[3*t+1]!
        let z := col[3*t+2]!
        next := {next with cols := next.cols.modify i (·.push (Form.xor x (Form.xor y z)))}
        if let some c ← carry i x y z then
          if i+1 < k then next := {next with cols := next.cols.modify (i+1) (·.push c)}
          else if acc.mode == .cyclic then next := {next with cols := next.cols.modify 0 (·.push c)}
          else
            -- At the negacyclic wrap, -c = (1-c) - 1.
            next := next.push (Form.inv c) 0
            next := {next with const := next.const - 1}
  for i in [:k] do
    let col := acc.cols[i]!
    next := {next with cols := next.cols.modify i (· ++ col.extract (3*triples[i]!) col.size)}
  return next

end Acc

/-- Signed binary digits of n, as (shift, negative). -/
private def signedDigits (n : Nat) : List (Nat × Bool) := Id.run do
  let mut n := n
  let mut shift := 0
  let mut out := []
  while n > 0 do
    if n % 2 == 1 then
      if n % 4 == 3 then out := (shift, true) :: out; n := n+1
      else out := (shift, false) :: out; n := n-1
    n := n/2
    shift := shift+1
  return out

/-- Add `±2^shift * c * x` with the shorter signed-digit form of c or c-N. -/
def constTimes (acc : Acc) (x : Bus) (c : Int) (shift : Nat) (neg : Bool) : Acc :=
  let n := acc.modulus
  let c := c % n
  let up := signedDigits c.toNat
  let down := (signedDigits (n - c).toNat).map fun (s, d) => (s, !d)
  let digits := if c == 0 then [] else if down.length < up.length then down else up
  digits.foldl (fun acc (s, d) => acc.word x (shift+s) (d != neg)) acc

/-- Add `-2xy * 2^shift`. Each digit j adds `2^(shift+j)*x` with its placed
bits XORed with `y_j`, which equals `(1-2y_j)` times the placed word minus
`y_j*C_j`, where `C_j` is the placed weight sum plus twice its constant.
Summing digits leaves `(2^|y|-1)x*2^shift - 2xy*2^shift`. -/
def productNeg2 (acc : Acc) (x y : Bus) (shift : Nat) : Acc := Id.run do
  let mut acc := acc
  for j in [:y.size] do
    let mut k : Int := 0
    let mut s : Int := 0
    for i in [:x.size] do
      match acc.place (shift+i+j) with
      | none => pure ()
      | some (c, neg) =>
        acc := acc.push (Form.xor (if neg then Form.inv x[i]! else x[i]!) y[j]!) c
        if neg then k := k - 2^c
        s := s + 2^c
    acc := {acc with const := acc.const + k}
    acc := constTimes acc #[y[j]!] (s + 2*k) 0 true
  return constTimes acc x (2^y.size - 1) shift true

/-- Add `-x^2 * 2^shift`. Halves recurse and the cross term uses signed digits.
Short leaves use each off-diagonal AND once at double weight. -/
private partial def squareNeg (acc : Acc) (x : Bus) (shift leaf : Nat) : BuildM Acc := do
  let mut acc := acc
  if x.size <= leaf then
    for i in [:x.size] do
      acc := acc.bit x[i]! (shift + 2*i) true
      for j in [:i] do
        let pos := shift + i + j + 1
        if (acc.place pos).isSome then acc := acc.bit (← product x[i]! x[j]!) pos true
    return acc
  let h := x.size / 2
  let lo := Bus.slice x 0 h
  let hi := Bus.slice x h (x.size - h)
  acc ← squareNeg acc lo shift leaf
  acc ← squareNeg acc hi (shift + 2*h) leaf
  return productNeg2 acc lo hi (shift + h)

/-- Final check of two words `x + y = t` modulo `2^k+1`, with x,y < 2^k and
`t <= 2^k-2`. The carry into bit zero is the complement of the carry out:
`x + y + (1-c) = (t+1) + 2^k c` holds for `x+y` in `{t, t+2^k+1}` only. -/
private def checkNegaPair (x y : Bus) (t : Nat) : BuildM Unit := do
  let k := x.size
  let res := Bus.const (t+1) k
  let carries := Bus.xor (Bus.xor x y) res
  for i in [:k] do
    let next := if i+1 < k then carries[i+1]! else Form.inv carries[0]!
    emitGate (Form.xor x[i]! y[i]!) (Form.xor y[i]! res[i]!) (Form.xor x[i]! next)

/-! Soundness of `checkNegaPair`. Words are bit functions and `value w k` is the
integer of the low k bits. `Rows x y t k` states the k emitted rows under one
assignment: `res` is `Bus.const (t+1) k`, `carry = x ⊕ y ⊕ res`, and row i is
`(x_i ⊕ y_i)(y_i ⊕ res_i) = x_i ⊕ next_i`. Each row is the carry out of a full
adder, so `x + y + c_0 = (t+1) + 2^k (1 - c_0)`. -/
namespace NegaPair

def value (w : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => value w n + (if w n then 2^n else 0)

theorem value_const (v : Nat) : ∀ n, value (fun i => (v >>> i) &&& 1 == 1) n = v % 2^n
  | 0 => by simp [value, Nat.mod_one]
  | n+1 => by
    rw [value, value_const v n, Nat.mod_pow_succ, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (v / 2^n) with h | h <;> simp [h]

/-- A ripple-carry adder: bit i sums to `r i` with carry `cy (i+1)`. -/
theorem ripple (x y r cy : Nat → Bool) : ∀ n,
    (∀ i < n, r i = (x i ^^ y i ^^ cy i)) →
    (∀ i < n, cy (i+1) = ((x i && y i) || (x i && cy i) || (y i && cy i))) →
    value x n + value y n + (cy 0).toNat = value r n + 2^n * (cy n).toNat
  | 0, _, _ => by simp [value]
  | n+1, hr, hc => by
    have ih := ripple x y r cy n (fun i hi => hr i (by omega)) (fun i hi => hc i (by omega))
    have hrn := hr n (by omega)
    have hcn := hc n (by omega)
    simp only [value, Nat.pow_succ]
    revert ih hrn hcn
    cases x n <;> cases y n <;> cases cy n <;> cases r n <;> cases cy (n+1) <;> simp <;> omega

def res (t i : Nat) : Bool := ((t+1) >>> i) &&& 1 == 1
def carry (x y : Nat → Bool) (t i : Nat) : Bool := x i ^^ y i ^^ res t i
def next (x y : Nat → Bool) (t k i : Nat) : Bool :=
  if i+1 < k then carry x y t (i+1) else !carry x y t 0

def Rows (x y : Nat → Bool) (t k : Nat) : Prop :=
  ∀ i < k, ((x i ^^ y i) && (y i ^^ res t i)) = (x i ^^ next x y t k i)

/-- The rows admit exactly the sums `t` and `t + 2^k + 1`, given `t ≤ 2^k - 2`. -/
theorem sound (x y : Nat → Bool) (t k : Nat) (ht : t + 1 < 2^k) (rows : Rows x y t k) :
    value x k + value y k = t ∨ value x k + value y k = t + 2^k + 1 := by
  have hk : 0 < k := by
    cases k with
    | zero => simp at ht
    | succ k => omega
  let cy := fun i => if i < k then carry x y t i else !carry x y t 0
  have h := ripple x y (res t) cy k
    (fun i hi => by
      show res t i = (x i ^^ y i ^^ (if i < k then carry x y t i else _))
      simp only [hi, ite_true, carry]
      cases x i <;> cases y i <;> cases res t i <;> rfl)
    (fun i hi => by
      have hrow := rows i hi
      show next x y t k i = _
      have hci : cy i = carry x y t i := by simp [cy, hi]
      rw [hci]
      revert hrow
      simp only [carry]
      cases x i <;> cases y i <;> cases res t i <;> cases next x y t k i <;> simp)
  have hval : value (res t) k = t + 1 := by
    show value (fun i => ((t+1) >>> i) &&& 1 == 1) k = t + 1
    rw [value_const, Nat.mod_eq_of_lt ht]
  rw [hval] at h
  simp only [cy, hk, ite_true, Nat.lt_irrefl, ite_false] at h
  revert h
  cases carry x y t 0 <;> simp <;> omega

theorem congr (x y : Nat → Bool) (t k : Nat) (ht : t + 1 < 2^k) (rows : Rows x y t k) :
    (value x k + value y k) % (2^k + 1) = t % (2^k + 1) := by
  rcases sound x y t k ht rows with h | h <;> rw [h]
  rw [Nat.add_assoc, Nat.add_mod_right]

end NegaPair

/-- Check that the summands vanish modulo the accumulator's modulus. A carry
off the top drops (2^w), wraps (2^k-1) or wraps negated (2^n+1). The two final
words are checked against minus the public constant. -/
private partial def checkAcc (acc : Acc) : BuildM Unit := do
  let k := acc.width
  let mut acc := acc
  while acc.cols.any (fun c => c.size > 2) do
    acc ← acc.compressLayer fun i x y z => do
      if acc.keepCarry i then return some (← majority x y z)
      return none
  let t := ((-acc.const) % acc.modulus).toNat
  if acc.mode == .nega && t + 2 > 2^k then
    -- Move the target into range with a constant two and compress again.
    return ← checkAcc {acc with cols := acc.cols.modify 1 (·.push Form.one), const := acc.const - 2}
  let x := acc.cols.map fun c => c[0]?.getD Form.zero
  let y := acc.cols.map fun c => c[1]?.getD Form.zero
  match acc.mode with
  | .trunc => checkAdd x y (Bus.const t k)
  | .cyclic =>
    if t != 0 then checkCircularPair x y (Bus.const t k)
    else
      -- x + y = (s + c)(2^k-1) for any bit s. Choosing s = x0 or y0 admits the
      -- honest sums 0, m and 2m, whose words are zero, complementary or all ones.
      let s := Form.inv (← product (Form.inv x[0]!) (Form.inv y[0]!))
      checkCircularPair x y (Array.replicate k s)
  | .nega => checkNegaPair x y t

/-- Leaves of a signed product: the low check modulo `2^low`, and per tree
`(j, e)` one fold split into `2^j-1` and `2^(2^i j)+1` for i < e. Squares up to
`leaf` bits use direct bit products. -/
structure Config where
  low : Nat
  trees : List (Nat × Nat)
  leaf : Nat := 8
  deriving Repr

/-- `r < p` for `p = 2^254 + t`, `t < 2^126`: if bit 254 is set, bits 126..253
are zero and the low 126 bits are below t. -/
private def canonicalSparse (x : Bus) : BuildM Unit := do
  let top := x[254]!
  for i in [126:254] do emitGate top x[i]! Form.zero
  let t := pallas - 2^254
  let mut less := Form.zero
  for i in [:126] do
    let bit := x[i]!
    if t.testBit i then less := Form.inv (← product bit (Form.inv less))
    else less ← product (Form.inv bit) less
  emitGate top (Form.inv less) Form.zero

/-- Check `-ab + pq + r = 0` (or `-a^2`) in one accumulator. For the low check
`2^w` the product costs a factor two, so it uses `w = low+1` and doubles q, r. -/
private def checkLeaf (acc : Acc) (a b q r : Bus) (square : Bool) (leaf : Nat) : BuildM Unit := do
  let mut acc := acc
  let half := match acc.mode with
    | .trunc => 0
    | .cyclic => acc.width - 1
    | .nega => 2*acc.width - 1
  let double := if acc.mode == .trunc && !square then 1 else 0
  if square then acc ← squareNeg acc a 0 leaf
  else acc := productNeg2 acc a b half
  acc := constTimes acc q pallas double false
  acc := acc.word r double
  checkAcc acc

/-- Split a cyclic residue v modulo `2^(2h)-1` into residues modulo `2^h-1`
and `2^h+1`. The cyclic half is `v0+v1`, checked with no carry bits. The
negacyclic half is `v0-v1` in h+1 bits. Its hint writes the quotient and then
the remainder to the same pins. -/
private def split (v : Bus) : BuildM (Bus × Bus) := do
  let h := v.size / 2
  let (cp, c) ← allocRaw h
  modify fun s => {s with steps := s.steps.push (.mersenneFold cp v[0]![0]! (2*h) h)}
  checkCircularPair (Bus.slice v 0 h) (Bus.slice v h h) c
  let (np, n) ← allocRaw (h+1)
  modify fun s => {s with steps := s.steps.push (.divRemConst np np (h+1) (2^h+1) v)}
  checkAcc ((Acc.new h .nega).word v 0 |>.word n 0 true)
  return (c, n)

/-- Leaf residues of a contiguous 255-bit value from one fold modulo
`2^(2^e j)-1`: moduli `2^j-1` and `2^(2^i j)+1` for i < e. -/
private def treeResidues (x : Bus) (j e : Nat) : BuildM (Array (Acc × Bus)) := do
  let mut v ← folded x (2^e * j)
  let mut out := #[]
  for _ in [:e] do
    let (c, n) ← split v
    out := out.push (Acc.new (v.size/2) .nega, n)
    v := c
  return out.push (Acc.new j .cyclic, v)

/-- The canonical product of a and b, or the square of a. Each operand must be
255 consecutive pins. With `late`, everything after the quotient and remainder
hint is marked as steps a witness writer may run later: they only check the
hint, and the caller reads nothing of theirs. -/
def signedProductBody (square : Bool) (cfg : Config) (a b : Bus) (late := false) : BuildM Bus := do
  let (qp,q) ← allocRaw 255
  let (rp,r) ← allocRaw 255
  modify fun s => {s with steps := s.steps.push (.productDivRem qp rp 255 pallas a b)}
  if late then modify fun s => {s with steps := s.steps.push .lateBegin}
  canonicalSparse r
  let w := if square then cfg.low else cfg.low + 1
  checkLeaf (Acc.new w .trunc) (Bus.extend a w) (Bus.extend b w) (Bus.extend q w) (Bus.extend r w) square cfg.leaf
  for (j, e) in cfg.trees do
    let as ← treeResidues a j e
    let bs ← if square then pure as else treeResidues b j e
    let qs ← treeResidues q j e
    let rs ← treeResidues r j e
    for i in [:as.size] do
      checkLeaf as[i]!.1 as[i]!.2 bs[i]!.2 qs[i]!.2 rs[i]!.2 square cfg.leaf
  if late then modify fun s => {s with steps := s.steps.push .lateEnd}
  return r

def signedProduct (square : Bool) (cfg : Config) : ChipDef := build (if square then "pallasSquare" else "pallasMul") 0 do
  let x ← inputs (if square then 255 else 510)
  let a := Bus.slice x 0 255
  signedProductBody square cfg a (if square then a else Bus.slice x 255 255)

/-- The schedule of both the product and the square frame: ten `2^j±1` pairs. -/
def pairConfig : Config :=
  {low := 59, trees := [16,17,19,22,23,25,26,27,29,31].map (·, 1)}

/-- Leaf moduli of a configuration: `2^low`, and for a tree `2^j-1` with
`2^(2^i j)+1`, i < e. -/
def leafModuli (cfg : Config) : List Nat :=
  2^cfg.low :: cfg.trees.flatMap fun (j, e) =>
    (2^j - 1) :: (List.range e).map fun i => 2^(2^i * j) + 1

-- Both sides of `ab = pq + r` are below 2^510 for 255-bit a, b, q, r.
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
theorem pairCover : 2^510 < (leafModuli pairConfig).foldl Nat.lcm 1 := by
  decide

/-- Check `-Σ c_i x_i + pq + r = 0` in one accumulator. -/
private def checkLinearLeaf (acc : Acc) (coeffs : Array Nat) (xs : Array Bus) (q r : Bus) : BuildM Unit := do
  let mut acc := acc
  for i in [:xs.size] do
    acc := constTimes acc xs[i]! coeffs[i]! 0 true
  checkAcc ((constTimes acc q pallas 0 false).word r 0)

/-- The leaves of a linear combination: the product schedule with a wider low
check, for the larger quotient. -/
def linearConfig : Config := {pairConfig with low := 61}

-- A sum of up to four products of a constant below p and a 255-bit value, and
-- pq + r for a 257-bit quotient, are both below 2^512.
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
theorem linearCover : 2^512 < (leafModuli linearConfig).foldl Nat.lcm 1 := by
  decide

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
/-- Both sides of a row's integer equation are below 2^512, hence below the
common multiple of the leaves: four products of a coefficient below p and a
255-bit value, and pq + r for a 257-bit quotient and a 255-bit remainder. -/
theorem linearSides (c₀ c₁ c₂ c₃ x₀ x₁ x₂ x₃ q r : Nat)
    (h₀ : c₀ < pallas) (h₁ : c₁ < pallas) (h₂ : c₂ < pallas) (h₃ : c₃ < pallas)
    (k₀ : x₀ < 2^255) (k₁ : x₁ < 2^255) (k₂ : x₂ < 2^255) (k₃ : x₃ < 2^255)
    (hq : q < 2^257) (hr : r < 2^255) :
    c₀*x₀ + c₁*x₁ + c₂*x₂ + c₃*x₃ < 2^512 ∧ pallas*q + r < 2^512 := by
  have small : pallas < 2^255 := by decide
  have term : ∀ c x : Nat, c < pallas → x < 2^255 → c*x < 2^510 := fun c x hc hx =>
    Nat.lt_of_lt_of_eq (Nat.mul_lt_mul'' (Nat.lt_trans hc small) hx) (by decide)
  have t₀ := term c₀ x₀ h₀ k₀
  have t₁ := term c₁ x₁ h₁ k₁
  have t₂ := term c₂ x₂ h₂ k₂
  have t₃ := term c₃ x₃ h₃ k₃
  have quotient : pallas*q ≤ pallas*(2^257-1) := Nat.mul_le_mul_left _ (by omega)
  have top : pallas*(2^257-1) + 2^255 < 2^512 := by decide
  exact ⟨by omega, by omega⟩

/-- Canonical values of public linear combinations modulo p. Row i returns
Σ_j rows[i][j] x_j for the 255-bit inputs x_j, in row order. Each row has a
hinted quotient q and remainder r, and every leaf checks
`-Σ c_j x_j + pq + r = 0`. With at most four terms and coefficients below p the
sum is below 2^512, and so is pq + r for a 257-bit q, so the congruences modulo
the leaves imply the integer equation (`linearCover`). The remainders occupy
consecutive pins. -/
def linearMap (name : String) (rows : Array (Array Nat)) (cfg := linearConfig) : ChipDef := build name 0 do
  let n := rows[0]!.size
  assert! n >= 1 && n <= 4 && rows.all fun row => row.size == n && row.all (· < pallas)
  let x ← inputs (255*n)
  let xs := (Array.range n).map fun j => Bus.slice x (255*j) 255
  let (rp, out) ← allocRaw (255*rows.size)
  let mut qs := #[]
  for i in [:rows.size] do
    let (qp, q) ← allocRaw 257
    modify fun s => {s with steps := s.steps.push (.linearDivRem qp (rp + 255*i) 257 pallas rows[i]! xs)}
    qs := qs.push q
  let rs := (Array.range rows.size).map fun i => Bus.slice out (255*i) 255
  for r in rs do canonicalSparse r
  let w := cfg.low
  for i in [:rows.size] do
    checkLinearLeaf (Acc.new w .trunc) rows[i]! (xs.map (Bus.extend · w)) (Bus.extend qs[i]! w) (Bus.extend rs[i]! w)
  for (j, e) in cfg.trees do
    let mut inputs := #[]
    for value in xs do
      inputs := inputs.push (← treeResidues value j e)
    for i in [:rows.size] do
      let q ← treeResidues qs[i]! j e
      let r ← treeResidues rs[i]! j e
      for leaf in [:q.size] do
        checkLinearLeaf q[leaf]!.1 rows[i]! (inputs.map (·[leaf]!.2)) q[leaf]!.2 r[leaf]!.2
  return out

/-- Check `-ab - Σ c_i x_i + pq + r = 0` in one accumulator. As in `checkLeaf`,
the product costs a factor two in the low check, which doubles every term in
one more bit. -/
private def checkProductLinearLeaf (acc : Acc) (a b : Bus) (coeffs : Array Nat) (xs : Array Bus) (q r : Bus) : BuildM Unit := do
  let half := match acc.mode with
    | .trunc => 0
    | .cyclic => acc.width - 1
    | .nega => 2*acc.width - 1
  let double := if acc.mode == .trunc then 1 else 0
  let mut acc := productNeg2 acc a b half
  for i in [:xs.size] do
    acc := constTimes acc xs[i]! coeffs[i]! double true
  checkAcc ((constTimes acc q pallas double false).word r double)

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
/-- Both sides of the product row's integer equation are below 2^512: a product
of two 255-bit values, two products of a coefficient below p and a 255-bit
value, and pq + r for a 257-bit quotient and a 255-bit remainder. -/
theorem productLinearSides (a b c₁ c₂ x₁ x₂ q r : Nat)
    (ha : a < 2^255) (hb : b < 2^255) (h₁ : c₁ < pallas) (h₂ : c₂ < pallas)
    (k₁ : x₁ < 2^255) (k₂ : x₂ < 2^255) (hq : q < 2^257) (hr : r < 2^255) :
    a*b + c₁*x₁ + c₂*x₂ < 2^512 ∧ pallas*q + r < 2^512 := by
  have small : pallas < 2^255 := by decide
  have term : ∀ c x : Nat, c < 2^255 → x < 2^255 → c*x < 2^510 := fun c x hc hx =>
    Nat.lt_of_lt_of_eq (Nat.mul_lt_mul'' hc hx) (by decide)
  have t₀ := term a b ha hb
  have t₁ := term c₁ x₁ (Nat.lt_trans h₁ small) k₁
  have t₂ := term c₂ x₂ (Nat.lt_trans h₂ small) k₂
  have quotient : pallas*q ≤ pallas*(2^257-1) := Nat.mul_le_mul_left _ (by omega)
  have top : pallas*(2^257-1) + 2^255 < 2^512 := by decide
  exact ⟨by omega, by omega⟩

/-- One round `(w, k) ↦ N (x⁵, v₁, v₂)` modulo p, for x = w₀+k₀, vⱼ = wⱼ+kⱼ and a
public matrix N whose row u starts with one. The inputs are three 255-bit
values w and three canonical constants k; the outputs are canonical.

The hints are x² and x⁴ with their quotients, and a quotient and remainder per
row. Row u is checked as `x·x⁴ + N_u1 v₁ + N_u2 v₂ = p q_u + r_u`, so the fifth
power itself is never a witness value. With s for x⁵ modulo p, r_u = s + N_u1 v₁
+ N_u2 v₂, and row i is checked in the public combination
`N_i0 r_u + (N_i1 - N_i0 N_u1) v₁ + (N_i2 - N_i0 N_u2) v₂`, which equals
`N_i0 s + N_i1 v₁ + N_i2 v₂`. Every value's residues are computed once per
tree and shared by the five equations. The squares use the product schedule
(`pairCover`), the rows the linear one (`linearSides`, `productLinearSides`,
`linearCover`). Everything after the hints only checks them. -/
def powerRound (name : String) (matrix : Array (Array Nat)) (cfg := pairConfig) : ChipDef := build name 0 do
  let u := ((Array.range 3).find? fun i => matrix[i]![0]! == 1).getD 3
  assert! u < 3 && matrix.size == 3 && matrix.all fun row => row.size == 3 && row.all (· < pallas)
  assert! cfg.trees == linearConfig.trees
  let b ← inputs (6*255)
  let mut lanes := #[]
  for j in [:3] do
    lanes := lanes.push (← Pallas.plus (Bus.slice b (255*j) 255) (Bus.slice b (255*(3+j)) 255))
  let x := lanes[0]!
  let v := #[lanes[1]!, lanes[2]!]
  let square := fun (a : Bus) => do
    let (qp, q) ← allocRaw 255
    let (rp, r) ← allocRaw 255
    modify fun s => {s with steps := s.steps.push (.productDivRem qp rp 255 pallas a a)}
    return (q, r)
  let (q2, x2) ← square x
  let (q4, x4) ← square x2
  let (rp, out) ← allocRaw 765
  let rs := (Array.range 3).map fun i => Bus.slice out (255*i) 255
  let coeffs := fun (i : Nat) =>
    if i == u then #[matrix[u]![1]!, matrix[u]![2]!]
    else #[matrix[i]![0]!] ++ #[1, 2].map fun j =>
      (matrix[i]![j]! + pallas*pallas - matrix[i]![0]! * matrix[u]![j]!) % pallas
  let operands := fun (i : Nat) => if i == u then v else #[rs[u]!] ++ v
  -- The unit row's hint comes first: the others read its remainder.
  let mut qs := Array.replicate 3 #[]
  for i in #[u] ++ (Array.range 3).filter (· != u) do
    let (qp, q) ← allocRaw 257
    let step := if i == u then .productLinearDivRem qp (rp + 255*u) 257 pallas x x4 (coeffs u) v
      else .linearDivRem qp (rp + 255*i) 257 pallas (coeffs i) (operands i)
    modify fun s => {s with steps := s.steps.push step}
    qs := qs.set! i q
  modify fun s => {s with steps := s.steps.push .lateBegin}
  for r in #[x2, x4] ++ rs do canonicalSparse r
  let low := cfg.low
  let cut := fun (value : Bus) (w : Nat) => Bus.extend value w
  checkLeaf (Acc.new low .trunc) (cut x low) (cut x low) (cut q2 low) (cut x2 low) true cfg.leaf
  checkLeaf (Acc.new low .trunc) (cut x2 low) (cut x2 low) (cut q4 low) (cut x4 low) true cfg.leaf
  let wide := linearConfig.low
  for i in [:3] do
    if i == u then
      let w := wide + 1
      checkProductLinearLeaf (Acc.new w .trunc) (cut x w) (cut x4 w) (coeffs u) (v.map (cut · w))
        (cut qs[u]! w) (cut rs[u]! w)
    else
      checkLinearLeaf (Acc.new wide .trunc) (coeffs i) ((operands i).map (cut · wide))
        (cut qs[i]! wide) (cut rs[i]! wide)
  for (j, e) in cfg.trees do
    let xr ← treeResidues x j e
    let x2r ← treeResidues x2 j e
    let x4r ← treeResidues x4 j e
    let q2r ← treeResidues q2 j e
    let q4r ← treeResidues q4 j e
    let mut vr := #[]
    for value in v do vr := vr.push (← treeResidues value j e)
    let mut qr := #[]
    let mut rr := #[]
    for i in [:3] do
      qr := qr.push (← treeResidues qs[i]! j e)
      rr := rr.push (← treeResidues rs[i]! j e)
    for leaf in [:xr.size] do
      let acc := xr[leaf]!.1
      checkLeaf acc xr[leaf]!.2 xr[leaf]!.2 q2r[leaf]!.2 x2r[leaf]!.2 true cfg.leaf
      checkLeaf acc x2r[leaf]!.2 x2r[leaf]!.2 q4r[leaf]!.2 x4r[leaf]!.2 true cfg.leaf
      let vs := vr.map (·[leaf]!.2)
      for i in [:3] do
        if i == u then
          checkProductLinearLeaf acc xr[leaf]!.2 x4r[leaf]!.2 (coeffs u) vs qr[u]![leaf]!.2 rr[u]![leaf]!.2
        else
          checkLinearLeaf acc (coeffs i) (#[rr[u]![leaf]!.2] ++ vs) qr[i]![leaf]!.2 rr[i]![leaf]!.2
  modify fun s => {s with steps := s.steps.push .lateEnd}
  return out

def joinSplitBackend : Pallas.Backend :=
  {Pallas.binaryBackend 16 with frames := #[signedProduct false pairConfig, signedProduct true pairConfig]}

end Ironwood.R1CS.Circuit.PastaResidues
