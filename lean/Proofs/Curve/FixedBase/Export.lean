import Proofs.Curve.FixedBase.Scalar

namespace Ironwood.R1CS.Circuit.JoinSplit.FixedLookup
open RecoveryBlake2 PoseidonProof PositionalPorts ParameterCheck PackedAdder
open RecoveryJoinSplit (Point)
open RecoveryJoinSplit.PallasGroup
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
set_option maxRecDepth 8192
attribute [local irreducible] generator entry prefixPoint

structure Family (C : ChipCircuit) (params : Parameters) (width : Nat) (base : Fin 4) where
  member : GroupMember C
  chip : ChipDef
  windows : checkBase member.group.body params width base

def register (C : ChipCircuit) (params : Parameters) (width : Nat) (base : Fin 4) (defs : Array ChipDef) :
    Option (Family C params width base) := do
  let m ← groupByName C (name base)
  let d ← defs.find? (fun d => d.body.name == name base)
  guard (d.inputBits == 255 && d.output.size == 510)
  if ok : checkBase m.group.body params width base then return ⟨m,d,ok⟩ else none

/-- The accumulator at the caller pins after consuming exactly n low windows. -/
private structure Acc (C : ChipCircuit) (g : ChipGroup) (inv width n : Nat) (base : Fin 4) where
  pin : Nat
  value : Global C (fun W => let w := g.pinVal W inv
    PointAt w pin (prefixPoint width n base w))

structure CallFamilies (C : ChipCircuit) where
  add : AdditionFamily C
  chord : ChordFamily C
  mul : PointFrame.CertifiedArithmetic C .mul
  sqr : PointFrame.CertifiedArithmetic C .square
  embedded : Option (ChordFrame.InlineSquare chord.member.group.body chord.l)
  childIndex : PortIndex
  addIndex : PortIndex
  chordIndex : PortIndex
  addFields : Array ChildUse
  chordFields : Array ChildUse

private theorem recordAt {C params width pos base} (f : Family C params width base)
    (ok : ParameterCheck.check params width pos) (hw : width=4 ∨ width=8)
    {inv} (active : inv < f.member.group.invocations) (j : Nat) (hj : j<count width) :
    Global C (fun W => let w := f.member.group.pinVal W inv
      let out := (windowAt width j).output
      PointAt w out (entry width j base w) ∧
      (resultBits width j = 765 → SquareAt w (out+510) (entry width j base w))) :=
  by
    intro pub W sat layout
    apply entryPins (width := width) (j := j) (base := base) (w := f.member.group.pinVal W inv)
    unfold entry
    exact placedWindow ok hw base f.windows sat layout f.member.member active ⟨j,hj⟩

private theorem curveEntry (width j : Nat) (base : Fin 4) (w : Nat → Bool) :
    (entry width j base w).onCurve := by unfold entry; exact forget_onCurve _

private theorem curvePrefix (width n : Nat) (base : Fin 4) (w : Nat → Bool) :
    (prefixPoint width n base w).onCurve := by unfold prefixPoint; exact forget_onCurve _

private def prefix? {C params width pos base} (f : Family C params width base) (calls : CallFamilies C)
    (ok : ParameterCheck.check params width pos) (hw : width=4 ∨ width=8)
    {inv} (active : inv < f.member.group.invocations) (uses : Array ChildUse) :
    (j : Nat) → j<count width → Option (Acc C f.member.group inv width (j+1) base)
  | 0,hj => some ⟨(windowAt width 0).output,by
      intro pub W sat layout
      dsimp only
      rw [← firstPoint hw]
      exact (recordAt f ok hw active 0 hj sat layout).1⟩
  | i+1,hj => do
    let g := f.member.group
    let out := (windowAt width (i+1)).output
    have record := @recordAt C params width pos base f ok hw inv active (i+1) hj
    let prev ← prefix? f calls ok hw active uses i (by omega)
    let use ← uses[i]?
    let step : Option (PLift (Global C (fun W => let w := g.pinVal W inv
      PointAt w use.site.retPin ((entry width (i+1) base w).add (prefixPoint width (i+1) base w))))) := do
      if wide : resultBits width (i+1) = 765 then
        let sum ← additionProof? calls.childIndex calls.addIndex calls.add calls.mul calls.sqr calls.addFields
          g inv out prev.pin (out+510) use
        return ⟨fun sat layout => sum.down sat layout _ _ (curveEntry _ _ _ _) (curvePrefix _ _ _ _)
          (record sat layout).1 (prev.value sat layout) ((record sat layout).2 wide)⟩
      else
        let sum ← chordProof? calls.childIndex calls.chordIndex calls.chord calls.mul calls.sqr calls.embedded
          calls.chordFields g inv out prev.pin use
        return ⟨fun sat layout => sum.down sat layout _ _ (curveEntry _ _ _ _) (curvePrefix _ _ _ _)
          (record sat layout).1 (prev.value sat layout)⟩
    let sum ← step
    return ⟨use.site.retPin,by
      intro pub W sat layout
      dsimp only
      rw [← entry_add hw hj]
      exact sum.down sat layout⟩

def Result {C params width base} (f : Family C params width base) (inv : Nat) :=
  Global C (fun W => let w := f.member.group.pinVal W inv
    ∀ k : Fin 510, parity w (f.chip.output[k.val]?.getD #[]).toList =
      PointFrame.coordBit (RecoveryJoinSplit.PointAddition.coordinates (forget (scalar w • generator base))) k)

/-- All 510 ABI output bits equal scalar multiplication of the designated
Orchard base by the integer in this invocation's 255 physical scalar pins. -/
def verifyMultiplier {C params width pos base} (f : Family C params width base) (calls : CallFamilies C)
    (ok : ParameterCheck.check params width pos) (hw : width=4 ∨ width=8) (inv : Nat) (allUses : Array ChildUse) :
    Option (PLift (Result f inv)) := do
  if active : inv < f.member.group.invocations then
    let uses := allUses.filter (fun a => a.parent.body.name == name base && a.parentIndex == inv)
    let n := count width-1
    have last : n+1 = count width := by rcases hw with rfl|rfl <;> decide
    let acc ← prefix? f calls ok hw active uses n (by omega)
    if out : f.chip.output = Array.ofFn (fun k : Fin 510 => #[acc.pin+k.val]) then
      return ⟨by
        intro pub W sat layout
        dsimp only
        intro k
        have v := acc.value sat layout k
        simp only [prefixPoint,last,prefix_end hw] at v
        rw [out,Array.getElem?_ofFn,dite_eq_left k.isLt]
        change (_ ^^ false) = _
        simpa only [Bool.xor_false] using v⟩
  none

end Ironwood.R1CS.Circuit.JoinSplit.FixedLookup
