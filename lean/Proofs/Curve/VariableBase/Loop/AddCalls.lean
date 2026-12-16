import Proofs.Curve.VariableBase.Loop.AddFormula
import Proofs.Curve.VariableBase.Points

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourAdd
open PackedAdder PointFrame PointSelectors PositionalPorts PoseidonProof RecoveryBlake2
open DoubleAddFrame (mulCall mulRead Squares)
open RecoveryJoinSplit.PallasGroup (G forget forget_add forget_onCurve)
open RecoveryJoinSplit.PointAddition (coordinates)
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩
set_option maxRecDepth 8192

def leaf (src dst : Nat) : ResidueIdentity.Leaf := ⟨.square ⟨src,255⟩,[],⟨dst-255,255⟩,⟨dst,255⟩⟩

private def inlineAt (d : ChipDef) (src dst e : Nat) (wide : Array ResidueFold.Site) (splits : Array ResidueSplit.Site) :
    Option {plan : ResidueIdentity.Schedule // plan.check d.body (leaf src dst)} := do
  let fields ← (ResidueIdentity.schedulesFor d #[leaf src dst] wide splits e (dst+255)).toOption
  let (_,plan) ← fields[0]?
  if h : plan.check d.body (leaf src dst) then return ⟨plan,h⟩ else none

private theorem inlineSound {b : ChipBody} {src dst} {plan : ResidueIdentity.Schedule}
    (checked : plan.check b (leaf src dst)) {w : Nat → Bool} (sat : b.LocalHolds w) (one : w 0=true) :
    Squares w src dst := by
  intro v ready
  have h := (ResidueIdentity.field_sound checked one sat).2
  change natAt w dst=(natAt w src*natAt w src+0)%RecoveryJoinSplit.baseModulus at h
  change natAt w src=v.val at ready
  change natAt w dst=(v.val*v.val)%RecoveryJoinSplit.baseModulus
  simpa only [Nat.add_zero,ready] using h

attribute [local irreducible] Trees.check firstGates secondGates lastGates ret ResidueIdentity.Schedule.check leaf

structure Family (C : ChipCircuit) where
  group : GroupMember C
  chip : ChipDef
  trees : Trees
  control : trees.check group.group.body
  first : firstGates group.group.body
  next : secondGates group.group.body
  last : lastGates group.group.body
  outputs : ret group.group.body chip.output
  sq1 : {plan : ResidueIdentity.Schedule // plan.check group.group.body (leaf 5362 5872)}
  sq2 : {plan : ResidueIdentity.Schedule // plan.check group.group.body (leaf 36407 36917)}

def register (C : ChipCircuit) (defs : Array ChipDef) : Option (Family C) := do
  let g ← groupByName C "jsDoubleAdd"
  let d ← defs.find? (·.body.name=="jsDoubleAdd")
  let body := g.group.body
  let actual := {d with body:=body}
  let t ← Trees.locate body
  let wide ← ResidueFold.locateWide actual
  let splits ← ResidueSplit.locate actual
  let sq1 ← inlineAt actual 5362 5872 4087 wide splits
  let sq2 ← inlineAt actual 36407 36917 34996 wide splits
  if h : t.check body ∧ firstGates body ∧ secondGates body ∧ lastGates body ∧ ret body d.output then
    return ⟨g,d,t,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,sq1,sq2⟩
  else none

def TangentAt (w : Nat → Bool) (pin : Nat) (p : G) := ∀ k : Fin 255,
  w (pin+k.val)=(triple ((coordinates (forget p)).1*(coordinates (forget p)).1)).val.testBit k.val

def invocation {C : ChipCircuit} (ix fx : PortIndex) (f : Family C) (mul : CertifiedArithmetic C .mul)
    (fields : Array ChildUse) (g : ChipGroup) (inv acc tab cache : Nat) (raw : ChildUse) :
    Option (PLift (Global C fun W => ∀ p q : G,
      PointAt (g.pinVal W inv) acc (forget p) → PointAt (g.pinVal W inv) tab (forget q) →
      TangentAt (g.pinVal W inv) cache q → PointAt (g.pinVal W inv) raw.site.retPin (forget ((p+q)+p)))) := do
  let a := {raw with parent:=g,parentIndex:=inv,child:=f.group.group,definition:=f.chip}
  let m1 ← fieldWitness? fx f.group.group a.childIndex fields (mulCall 4595 4340 5107) mul
  let m2 ← fieldWitness? fx f.group.group a.childIndex fields (mulCall 35130 34875 35641) mul
  let m3 ← fieldWitness? fx f.group.group a.childIndex fields (mulCall 36407 62595 62850) mul
  if hh : addition a C ix acc tab cache ∧ a.childIndex<a.child.invocations then
    return ⟨by
      intro pub W sat layout p q lhs rhs cached k
      obtain ⟨h,active⟩ := hh
      simp only [addition,Bool.and_eq_true,beq_iff_eq,and_assoc] at h
      obtain ⟨link,size,retSize,al,ar,ax⟩ := h
      let w := a.child.pinVal W a.childIndex
      have l : PointAt w 1 (forget p) := fun i => (blockBit sat link al (by omega) i).trans (lhs i)
      have r : PointAt w 511 (forget q) := fun i => (blockBit sat link ar (by omega) i).trans (rhs i)
      have input : InputPoints w (coordinates (forget p)) (coordinates (forget q)) :=
        ⟨l.reads.1,l.reads.2,r.reads.1,r.reads.2⟩
      have tangent : Reads w 1021 (triple ((coordinates (forget q)).1*(coordinates (forget q)).1)) :=
        readsOfBits fun i hi => (blockBit sat link ax (by omega) ⟨i,hi⟩).trans (cached ⟨i,hi⟩)
      have holds := C.frameHolds_of_checkedPlacement layout sat f.group.member active
      have one := sat.1.2.2.1
      have ops : Products w := ⟨mulRead sat layout m1,inlineSound f.sq1.prop holds one,mulRead sat layout m2,
        inlineSound f.sq2.prop holds one,mulRead sat layout m3⟩
      have val := sound holds one f.control f.first f.next f.last f.outputs ops _ _ (forget_onCurve p) (forget_onCurve q) input tangent k
      have lane := arithmeticReturn sat link (i:=k.val) (by rw [retSize];exact k.isLt)
      rw [ChildUse.result,evalForm] at lane
      simpa only [forget_add] using lane.trans val⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourAdd
