import Proofs.Curve.Addition.Frame
import Proofs.Arithmetic.Field.Call

namespace Ironwood.R1CS.Circuit.JoinSplit.PointFrame
open PoseidonProof RecoveryBlake2 PackedAdder
open RecoveryJoinSplit.PointAddition (coordinates)
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

inductive ProductCall where
  | slopeDen | square | slopeDiff
  deriving DecidableEq

def ProductCall.kind : ProductCall → Arithmetic
  | .square => .square | _ => .mul

def ProductCall.operand (k : ProductCall) (i : Nat) : Source := .pin <|
  if i=0 then 6896 else match k with
    | .slopeDen => 6641 | .square => 6896 | .slopeDiff => 9195

def ProductCall.result : ProductCall → Nat
  | .slopeDen => 7407 | .square => 7662 | .slopeDiff => 9450

/-- A scalar-valued field call with its complete physical operand and return ABI. -/
structure FieldCall where
  kind : Arithmetic
  operand : Nat → Source
  result : Nat

def ProductCall.call (k : ProductCall) : FieldCall := ⟨k.kind,k.operand,k.result⟩

def FieldCall.checkAt (k : FieldCall) (C : ChipCircuit) (ix : PortIndex)
    (g : ChipGroup) (inv : Nat) (use : ChildUse) (out : Nat → Nat) : Bool :=
  let a := {use with parent := g,parentIndex := inv}
  a.site.retPin == k.result && a.childIndex < a.child.invocations &&
    a.check C ix && a.typedAt k.kind k.operand out

def FieldCall.check (k : FieldCall) (C : ChipCircuit) (ix : PortIndex) (g : ChipGroup) (inv : Nat) (use : ChildUse) :=
  k.checkAt C ix g inv use k.kind.output

structure FieldWitness (C : ChipCircuit) (ix : PortIndex) (g : ChipGroup) (inv : Nat) (k : FieldCall) where
  use : ChildUse
  member : use.child ∈ C.groups.toList
  output : Nat → Nat
  wires : k.checkAt C ix g inv use output
  contract : k.kind.GlobalAt C use.child output

abbrev ProductWitness (C : ChipCircuit) (ix : PortIndex) (g : ChipGroup) (inv : Nat) (k : ProductCall) :=
  FieldWitness C ix g inv k.call

theorem FieldWitness.value {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) (placed : checkFramePlacement C.numPackets 0 C.groups.toList)
    {ix g inv k} (cert : FieldWitness C ix g inv k) (hasOutput : 0 < k.kind.outputs) :
    natAt (g.pinVal W inv) k.result =
      (k.kind.value (fun i => ((k.operand i).read (g.pinVal W inv) : F)) 0).val := by
  let a := { cert.use with parent := g,parentIndex := inv }
  have h := cert.wires
  simp only [FieldCall.checkAt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨r,bound⟩,wire⟩,typed⟩ := h
  have result := placedArithmeticAt (a := a) sat wire typed
    (cert.contract _ bound sat placed) hasOutput
  simpa only [a,Nat.mul_zero,Nat.add_zero,r] using result

/-- Composition with the checked field certificates eliminates all three
arithmetic postconditions from the point-addition frame. -/
theorem productsFromCalls {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) (placed : checkFramePlacement C.numPackets 0 C.groups.toList)
    {ix g inv} (calls : (k : ProductCall) → ProductWitness C ix g inv k) {s : F}
    (slope : Reads (g.pinVal W inv) 6896 s) : Products (g.pinVal W inv) s := by
  let w := g.pinVal W inv
  change natAt w 6896 = s.val at slope
  constructor
  · intro d den
    change natAt w 6641 = d.val at den
    have h := FieldWitness.value sat placed (calls .slopeDen) (by decide)
    change natAt w 7407 = ((natAt w 6896 : F)*(natAt w 6641 : F)).val at h
    change natAt w 7407 = (s*d).val
    simpa only [slope,den,ZMod.natCast_zmod_val] using h
  · have h := FieldWitness.value sat placed (calls .square) (by decide)
    change natAt w 7662 = ((natAt w 6896 : F)*(natAt w 6896 : F)).val at h
    change natAt w 7662 = (s*s).val
    simpa only [slope,ZMod.natCast_zmod_val] using h
  · intro d dx
    change natAt w 9195 = d.val at dx
    have h := FieldWitness.value sat placed (calls .slopeDiff) (by decide)
    change natAt w 9450 = ((natAt w 6896 : F)*(natAt w 9195 : F)).val at h
    change natAt w 9450 = (s*d).val
    simpa only [slope,dx,ZMod.natCast_zmod_val] using h

theorem placed {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    {g : ChipGroup} {inv : Nat} (member : g ∈ C.groups.toList) (active : inv < g.invocations)
    {ix} (calls : (k : ProductCall) → ProductWitness C ix g inv k)
    {c t out} (control : PointSelectors.Controls.check c g.body t) (tail : PointSelectors.Tail.check t g.body out)
    (slope : slopeGates g.body c) (coords : formulaGates g.body t)
    {p q : RecoveryJoinSplit.Point} (hp : p.onCurve) (hq : q.onCurve)
    (input : Inputs (g.pinVal W inv) (coordinates p) (coordinates q)) (k : Fin 510) :
    parity (g.pinVal W inv) (out[k.val]?.getD #[]).toList =
    (if k.val < 255 then (coordinates (p.add q)).1.val.testBit k.val
     else (coordinates (p.add q)).2.val.testBit (k.val-255)) :=
  sound (C.frameHolds_of_checkedPlacement layout sat member active) sat.1.2.2.1 control tail slope coords hp hq input
    (fun _ h => productsFromCalls sat layout calls h) k

/-- The same checked field implementation serves all invocations of that operation. -/
structure CertifiedArithmetic (C : ChipCircuit) (kind : Arithmetic) where
  group : ChipGroup
  member : group ∈ C.groups.toList
  output : Nat → Nat
  contract : kind.GlobalAt C group output

def certifyArithmetic (C : ChipCircuit) (kind : Arithmetic) (name : String) (plan : Nat → ResidueIdentity.Schedule) :
    Option (CertifiedArithmetic C kind) := do
  let g ← C.groups.attach.find? (fun g => g.val.body.name == name)
  if h : kind.certified g.val.body plan then
    have member : g.val ∈ C.groups.toList := by simpa using g.property
    return ⟨g.val,member,kind.output,Arithmetic.globalOfLocal member (arithmeticFamily_sound h)⟩
  else none

def fieldWitness? {C : ChipCircuit} (ix : PortIndex) (g : ChipGroup) (inv : Nat) (uses : Array ChildUse)
    (k : FieldCall) (family : CertifiedArithmetic C k.kind) : Option (FieldWitness C ix g inv k) := do
  let old ← uses.find? (fun a => a.parentIndex == inv && a.site.retPin == k.result)
  let a := {old with parent := g,parentIndex := inv,child := family.group}
  if h : k.checkAt C ix g inv a family.output then
    return ⟨a,family.member,family.output,h,family.contract⟩
  else none

def invocation? {C : ChipCircuit} (ix : PortIndex) (g : ChipGroup) (inv : Nat) (uses : Array ChildUse)
    (mul : CertifiedArithmetic C .mul) (sqr : CertifiedArithmetic C .square) :
    Option ((k : ProductCall) → ProductWitness C ix g inv k) := do
  let d ← fieldWitness? ix g inv uses (ProductCall.slopeDen).call mul
  let s ← fieldWitness? ix g inv uses (ProductCall.square).call sqr
  let x ← fieldWitness? ix g inv uses (ProductCall.slopeDiff).call mul
  return fun | .slopeDen => d | .square => s | .slopeDiff => x

end Ironwood.R1CS.Circuit.JoinSplit.PointFrame
