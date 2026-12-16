import Circuit.JoinSplit.Group
import Init.Data.Nat.PowMod

namespace Ironwood.R1CS.Circuit.JoinSplit.Poseidon
open BodyBuilder

private def p := Pallas.modulus
private abbrev Matrix := Array Nat

private def dot (a b x y : Nat) := (a*x+b*y) % p

private def product (a b : Matrix) : Matrix :=
  (Array.range 4).map fun i =>
    let r := 2*(i/2)
    let c := i%2
    dot a[r]! a[r+1]! b[c]! b[c+2]!

private def transform (a : Matrix) (x y : Nat) :=
  #[dot a[0]! a[1]! x y, dot a[2]! a[3]! x y]

/-- In partial round i, carry the two unsboxed lanes in basis B^(56-i),
where B is the bottom-right 2x2 block of M. The linear layer in these
coordinates has an identity bottom-right block. The first three full rounds
and the last four full rounds use the original basis. -/
private structure SparsePlan where
  entryMds : Matrix
  partialArgs : Array (Array Nat)
  deriving Inhabited

private def prepare (params : Parameters) : SparsePlan := Id.run do
  let m := params.mds
  let b := #[m[4]!, m[5]!, m[7]!, m[8]!]
  let det := (b[0]!*b[3]! + p - (b[1]!*b[2]!)%p)%p
  assert! det != 0
  let invDet := Nat.powMod det (p-2) p
  let invB := #[b[3]!, p-b[1]!, p-b[2]!, b[0]!].map fun x => x*invDet%p
  let id := #[1,0,0,1]
  let entry := (Array.range 56).foldl (fun acc _ => product acc b) id
  -- Compose the new basis with the preceding full round's MDS at export time.
  let entryMds := (Array.range 9).map fun j =>
    let c := j%3
    if j < 3 then m[j]! else
      (transform entry m[c+3]! m[c+6]!)[j/3-1]!
  let mut basis := entry
  let mut inverse := (Array.range 56).foldl (fun acc _ => product acc invB) id
  let mut args := #[]
  for r in [4:60] do
    let rc := params.rounds.extract (3*r) (3*r+3)
    let next := product basis invB
    let constants := #[rc[0]!] ++ transform basis rc[1]! rc[2]!
    let top := #[dot m[1]! m[2]! inverse[0]! inverse[2]!,
                 dot m[1]! m[2]! inverse[1]! inverse[3]!]
    args := args.push (constants ++ top ++ transform next m[3]! m[6]!)
    inverse := product b inverse
    basis := next
  assert! basis == id && inverse == id
  return ⟨entryMds,args⟩

private def pow5 (ops : Backend) (x : Bus) : BuildM Bus := do
  ops.mul x (← ops.sq (← ops.sq x))

private def fullRound (ops : Backend) (name : String) (mds : Matrix) := build name 0 do
  let b ← inputs (6*255)
  let mut state := #[]
  for j in [:3] do
    let x ← ops.plus (Bus.slice b (255*j) 255) (Bus.slice b (255*(3+j)) 255)
    state := state.push (← pow5 ops x)
  let mut result := #[]
  for i in [:3] do
    let mut terms := #[]
    for j in [:3] do
      terms := terms.push (← ops.mul (Bus.const mds[3*i+j]! 255) state[j]!)
    result := result ++ (← ops.plus terms[0]! (← ops.plus terms[1]! terms[2]!))
  return result

private def partialRound (ops : Backend) (m00 : Nat) := build "jsPoseidonPartial" 0 do
  let b ← inputs (10*255)
  let lane := fun i => Bus.slice b (i*255) 255
  let s ← pow5 ops (← ops.plus (lane 0) (lane 3))
  let y ← ops.plus (lane 1) (lane 4)
  let z ← ops.plus (lane 2) (lane 5)
  let top ← ops.plus (← ops.mul (Bus.const m00 255) s)
    (← ops.plus (← ops.mul (lane 6) y) (← ops.mul (lane 7) z))
  return top ++ (← ops.plus y (← ops.mul (lane 8) s)) ++ (← ops.plus z (← ops.mul (lane 9) s))

/-! A fixed basis for the partial rounds.

A partial round maps v to M (S(v₀+k₀), v₁+k₁, v₂+k₂). Write M = [[m, tᵀ], [c, B]]
with a 2x2 block B, and carry w = T v for T = diag(γ, A). Since
S(γx) = γ⁵ S(x), the round in w is w ↦ N (S(w₀+γk₀), (w₁,w₂)+A(k₁,k₂)) for any
N with N diag(γ⁵, A) = T M. Taking A = γ⁵ [c, Bc]⁻¹ gives

  N = [[δm, δ t·c, δ t·Bc], [1, 0, -det B], [0, 1, tr B]],  δ = γ⁻⁴,

the same matrix in every round, with four nontrivial entries once γ is chosen
so that one entry of the top row is a small integer. One linear frame then
serves all partial rounds. The full round before them applies T M and the last
partial round applies M diag(γ⁵, A)⁻¹, which returns to the original basis. -/
namespace Fixed

private abbrev Rows := Array (Array Nat)

private def mulRows (a b : Rows) : Rows :=
  a.map fun row => (Array.range b[0]!.size).map fun j =>
    (Array.range row.size).foldl (fun acc k => (acc + row[k]! * b[k]![j]!) % p) 0

private def apply (a : Rows) (v : Array Nat) : Array Nat :=
  a.map fun row => (Array.range v.size).foldl (fun acc k => (acc + row[k]! * v[k]!) % p) 0

private def inverse (x : Nat) := Nat.powMod x (p-2) p

/-- A square root modulo p by the Tonelli-Shanks algorithm. The caller's use of
the result does not depend on this search: `plan` checks the identities that
the basis must satisfy. -/
private def sqrt? (x : Nat) : Option Nat := Id.run do
  let x := x % p
  let mut twos := 0
  while (p-1) % 2^(twos+1) == 0 do twos := twos+1
  let odd := (p-1) >>> twos
  let mut z := 2
  while Nat.powMod z ((p-1)/2) p != p-1 do z := z+1
  let mut m := twos
  let mut c := Nat.powMod z odd p
  let mut t := Nat.powMod x odd p
  let mut r := Nat.powMod x ((odd+1)/2) p
  for _ in [:twos] do
    if t == 1 then break
    let mut i := 0
    let mut u := t
    while u != 1 && i < m do
      u := u*u % p
      i := i+1
    if i == m then return none
    let b := Nat.powMod c (2^(m-i-1)) p
    m := i
    c := b*b % p
    t := t*c % p
    r := r*b % p
  return if r*r % p == x then some r else none

private def fourthRoot? (x : Nat) : Option Nat := do
  let r ← sqrt? x
  (sqrt? r).orElse fun _ => sqrt? (p - r)

structure Plan where
  /-- M, N, T and T⁻¹. -/
  mds : Rows
  mix : Rows
  basis : Rows
  unbasis : Rows
  /-- T k for the round constants k of each partial round. -/
  constants : Rows
  deriving Inhabited

def plan (params : Parameters) : Except String Plan := do
  let m : Rows := (Array.range 3).map fun i => params.mds.extract (3*i) (3*i+3)
  let c := #[m[1]![0]!, m[2]![0]!]
  let b : Rows := #[#[m[1]![1]!, m[1]![2]!], #[m[2]![1]!, m[2]![2]!]]
  let t : Rows := #[#[m[0]![1]!, m[0]![2]!]]
  let bc := apply b c
  let det := (c[0]!*bc[1]! + (p - c[1]!*bc[0]! % p)) % p
  if det == 0 then throw "the first column of the Poseidon matrix is an eigenvector of its block"
  let tops := #[m[0]![0]!, (apply t c)[0]!, (apply t bc)[0]!]
  -- The smallest n such that some top entry becomes n for a fourth power δ⁻¹.
  let mut gamma := 0
  for n in [1:256] do
    for top in tops do
      if gamma == 0 && top != 0 then
        if let some g := fourthRoot? (top * inverse n % p) then gamma := g
  if gamma == 0 then throw "no small top entry for the Poseidon partial basis"
  let mu := Nat.powMod gamma 5 p
  let scale := fun (k : Nat) (rows : Rows) => rows.map fun row => row.map fun x => k*x % p
  -- A = μ [c, Bc]⁻¹ and its inverse [c, Bc] / μ.
  let a := scale (mu * inverse det % p) #[#[bc[1]!, p - bc[0]!], #[p - c[1]!, c[0]!]]
  let aInv := scale (inverse mu) #[#[c[0]!, bc[0]!], #[c[1]!, bc[1]!]]
  let diag := fun (k : Nat) (block : Rows) =>
    #[#[k % p, 0, 0], #[0, block[0]![0]! % p, block[0]![1]! % p], #[0, block[1]![0]! % p, block[1]![1]! % p]]
  let basis := diag gamma a
  let unbasis := diag (inverse gamma) aInv
  let mix := mulRows (mulRows basis m) (diag (inverse mu) aInv)
  -- These two identities are all that the rounds use: N diag(γ⁵, A) = T M, and
  -- the map that leaves the basis inverts the one that enters it.
  unless mulRows mix (diag mu a) == mulRows basis m && mulRows unbasis basis == diag 1 #[#[1, 0], #[0, 1]] do
    throw "the Poseidon partial basis does not satisfy its identities"
  -- A backend may fold the S-box product into the row that starts with one.
  unless mix[1]![0]! == 1 do throw "the Poseidon partial matrix has no unit row"
  let constants := (Array.range 56).map fun i => apply basis (params.rounds.extract (3*(i+4)) (3*(i+4)+3))
  return { mds := m, mix, basis, unbasis, constants }

/-- Add the round constants, apply the S-box to the first `sboxes` lanes and
then the linear layer. -/
private def round (ops : Backend) (name layer : String) (sboxes : Nat) := build name 0 do
  let b ← inputs (6*255)
  let mut state := #[]
  for j in [:3] do
    let x ← ops.plus (Bus.slice b (255*j) 255) (Bus.slice b (255*(3+j)) 255)
    state := state ++ (← if j < sboxes then pow5 ops x else pure x)
  invoke layer state 765

/-- The product of a block-diagonal matrix diag(g, A) with a state, by
multiplications with public constants. It is used twice per hash. -/
private def change (ops : Backend) (rows : Rows) (state : Bus) : BuildM Bus := do
  let lane := fun (j : Nat) => Bus.slice state (255*j) 255
  let times := fun (i j : Nat) => ops.mul (Bus.const rows[i]![j]! 255) (lane j)
  let mut out ← times 0 0
  for i in [1:3] do
    out := out ++ (← ops.plus (← times i 1) (← times i 2))
  return out

def frames (ops : Backend) (linear : String → Rows → ChipDef) (params : Parameters) (plan : Plan) :=
  let permutation := build "jsPoseidon" 0 do
    let input ← inputs 510
    let mut state := input ++ Bus.const (2^65) 255
    for r in [:64] do
      -- The partial rounds act on T times the state.
      if r == 4 then state ← change ops plan.basis state
      if r == 60 then state ← change ops plan.unbasis state
      let inside := 4 <= r && r < 60
      let args := if inside then plan.constants[r-4]! else params.rounds.extract (3*r) (3*r+3)
      let name := if inside then "jsPoseidonPartial" else "jsPoseidonFull"
      state ← invoke name (state ++ args.flatMap (Bus.const · 255)) 765
    return Bus.slice state 0 255
  -- A backend may have one frame for the whole partial round.
  let partialRound := match ops.powerRound with
    | some frame => #[frame "jsPoseidonPartial" plan.mix]
    | none => #[linear "pallasMix" plan.mix, round ops "jsPoseidonPartial" "pallasMix" 1]
  #[linear "pallasMds" plan.mds, round ops "jsPoseidonFull" "pallasMds" 3, permutation] ++ partialRound

end Fixed

def frames (ops : Backend) (params : Parameters) :=
  if let some linear := ops.linear then
    match Fixed.plan params with
    | .ok plan => Fixed.frames ops linear params plan
    | .error e => panic! e
  else
  let plan := prepare params
  let permutation := build "jsPoseidon" 0 do
    let input ← inputs 510
    let mut state := input ++ Bus.const (2^65) 255
    for r in [:64] do
      let partialRound := 4 <= r && r < 60
      let args := if partialRound then plan.partialArgs[r-4]!
        else params.rounds.extract (3*r) (3*r+3)
      let name := if partialRound then "jsPoseidonPartial" else if r == 3 then "jsPoseidonEnter" else "jsPoseidonFull"
      state ← invoke name (state ++ args.flatMap (Bus.const · 255)) 765
    return Bus.slice state 0 255
  #[fullRound ops "jsPoseidonFull" params.mds, fullRound ops "jsPoseidonEnter" plan.entryMds,
    partialRound ops params.mds[0]!, permutation]

end Ironwood.R1CS.Circuit.JoinSplit.Poseidon
