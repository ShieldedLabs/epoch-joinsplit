import Proofs.Hash.Poseidon.Correctness
import Circuit.JoinSplit

/-! Extract the optimized round constants and coefficient matrices from the
emitted Recovery definitions. The candidate bases are merely advice: all 64
round identities are checked against the independent Orchard parameters. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open Matrix

private def field (x : Nat) : F := RecoveryJoinSplit.baseFromNat x

def circuitWord (args : ArgBus) (off : Nat) : Option Nat := do
  let mut x := 0
  for k in [:255] do
    match ← args[off+k]? with
    | .bound #[] => pure ()
    | .bound #[0] => x := x + 2^k
    | _ => return ← none
  guard (x < RecoveryJoinSplit.baseModulus)
  return x

private def argWords (c : CallSite) (off count : Nat) : Option (Array Nat) :=
  (Array.range count).mapM (fun j => circuitWord c.args ((off+j)*255))

private def vec (a : Array Nat) : V := fun i => field a[i.val]!
private def mat (a : Array Nat) : M := fun i j => field a[3*i.val+j.val]!

private def coefficients (d : ChipDef) : Array Nat := d.calls.filterMap fun c =>
  if c.callee == "pallasMul" then circuitWord c.args 0 else none

private def basis (a : Array Nat) : Option Basis := do
  guard (a.size == 5)
  return ⟨field a[0]!,field a[1]!,field a[2]!,field a[3]!,field a[4]!⟩

private def sparseBasis (p : RecoveryJoinSplit.Parameters) (i : Nat) : Basis := Id.run do
  if i < 4 || 60 ≤ i then return .identity
  let mut t := Basis.identity
  for _ in [:60-i] do
    t := ⟨1,t.a * mds p 1 1 + t.b * mds p 2 1,t.a * mds p 1 2 + t.b * mds p 2 2,
      t.c * mds p 1 1 + t.d * mds p 2 1,t.c * mds p 1 2 + t.d * mds p 2 2⟩
  return t

private def partialMatrix (m00 : Nat) (extra : Array Nat) : M :=
  !![field m00,field extra[0]!,field extra[1]!; field extra[2]!,1,0; field extra[3]!,0,1]

private def sparse (p : RecoveryJoinSplit.Parameters) (defs : Array ChipDef) (perm : ChipDef) : Option Schedule := do
  let get := fun n => defs.find? (fun d => d.body.name == n)
  let full ← get "jsPoseidonFull"
  let enter ← get "jsPoseidonEnter"
  let partialFrame ← get "jsPoseidonPartial"
  let m := coefficients full
  let entry := coefficients enter
  let coeff := coefficients partialFrame
  guard (m.size == 9 && entry.size == 9 && coeff.size == 1 && perm.calls.size == 64)
  let rounds ← (Array.range 64).mapM fun i => do
    let call ← perm.calls[i]?
    let inside := 4 ≤ i && i < 60
    guard (call.callee == (if inside then "jsPoseidonPartial" else if i == 3 then "jsPoseidonEnter" else "jsPoseidonFull"))
    let args ← argWords call 3 (if inside then 7 else 3)
    let layer := if inside then partialMatrix coeff[0]! (args.extract 3 7) else mat (if i == 3 then entry else m)
    return Round.mk 1 (vec args) layer
  return ⟨fun i => rounds[i.val]!,fun i => sparseBasis p i.val,fun i => sparseBasis p i.val⟩

private def linearRows (d : ChipDef) : Option (Array Nat) := do
  let rows := d.steps.filterMap fun
    | .linearDivRem _ _ 257 p coeff _ => if p == RecoveryJoinSplit.baseModulus then some coeff else none
    | _ => none
  guard (rows.size == 3 && rows.all (fun row => row.size == 3))
  return rows.flatten

/-- A tuned power round fuses its S-box multiplication into the first linear
row whose product coefficient is one. The two others eliminate that product
using the result of the unit row. Recover all nine coefficients. -/
private def fusedRows (d : ChipDef) : Option M := do
  let unit := d.steps.filterMap fun
    | .productLinearDivRem _ rp 257 p _ _ coeff _ =>
      if p == RecoveryJoinSplit.baseModulus && coeff.size == 2 then some (rp,coeff) else none
    | _ => none
  let #[(pin,coeff)] := unit | none
  let #[firstPin] ← d.output[0]? | none
  let u := (pin-firstPin)/255
  guard (pin == firstPin+255*u && u < 3)
  let other := d.steps.filterMap fun
    | .linearDivRem _ atPin 257 p c _ =>
      if p == RecoveryJoinSplit.baseModulus && c.size == 3 then some (atPin,c) else none
    | _ => none
  guard (other.size == 2)
  let rows ← (Array.range 3).mapM fun i => do
    if i == u then return #[1,field coeff[0]!,field coeff[1]!]
    let (_,c) ← other.find? (fun a => a.1 == firstPin+255*i)
    return #[field c[0]!,field c[1]!+field c[0]!*field coeff[0]!,field c[2]!+field c[0]!*field coeff[1]!]
  return fun i j => (rows[i.val]!)[j.val]!

private def fixed (defs : Array ChipDef) (perm : ChipDef) : Option Schedule := do
  let mdsFrame ← defs.find? (fun d => d.body.name == "pallasMds")
  let fused ← defs.find? (fun d => d.body.name == "jsPoseidonPartial")
  let m ← linearRows mdsFrame
  let mix ← fusedRows fused
  let change := coefficients perm
  guard (change.size == 10)
  let t ← basis (change.extract 0 5)
  let inv ← basis (change.extract 5 10)
  let sites := perm.calls.filter (fun c => c.callee == "jsPoseidonFull" || c.callee == "jsPoseidonPartial")
  guard (sites.size == 64)
  let rounds ← (Array.range 64).mapM fun i => do
    let call ← sites[i]?
    let inside := 4 ≤ i && i < 60
    guard (call.callee == (if inside then "jsPoseidonPartial" else "jsPoseidonFull"))
    let args ← argWords call 3 3
    let change := if i == 4 then t.matrix else if i == 60 then inv.matrix else 1
    return Round.mk change (vec args) (if inside then mix else mat m)
  return ⟨fun i => rounds[i.val]!,fun i => if 4 < i.val && i.val ≤ 60 then t else .identity,
    fun i => if 4 ≤ i.val && i.val < 60 then t else .identity⟩

def fromFrames (defs : Array ChipDef) (tuned : Bool) : Option Schedule := do
  let perm ← defs.find? (fun d => d.body.name == "jsPoseidon")
  if tuned then fixed defs perm else sparse RecoveryJoinSplit.Orchard.parameters defs perm

theorem derivesPoseidon {s : Schedule} (ok : s.check RecoveryJoinSplit.Orchard.parameters)
    (x y : RecoveryJoinSplit.Base) :
    ((List.finRange 64).foldl (fun v i => (s.round i).eval i v) (initial x y)) 0 =
      RecoveryJoinSplit.poseidon RecoveryJoinSplit.Orchard.parameters x y := by
  rw [fold_eq ok,spec]

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
