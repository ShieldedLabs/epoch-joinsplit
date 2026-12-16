import Proofs.Curve.Addition.Chord.Frame
import Proofs.Curve.Addition.Calls
import Proofs.Arithmetic.Residues.FieldExport

namespace Ironwood.R1CS.Circuit.JoinSplit.ChordFrame
open PointFrame (FieldCall FieldWitness CertifiedArithmetic fieldWitness? InputPoints Reads coordBit)
open PoseidonProof RecoveryBlake2 ResidueIdentity PackedAdder
open RecoveryJoinSplit.PointAddition (coordinates)
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

private def mul (second target : Nat) : FieldCall :=
  ⟨.mul,fun i => .pin (if i=0 then 2808 else second),target⟩

private def sq (l : FormulaLayout) : FieldCall := ⟨.square,fun _ => .pin 2808,l.square⟩

def FormulaLayout.squareLeaf (l : FormulaLayout) : Leaf :=
  ⟨.square ⟨2808,255⟩,[],⟨l.square-255,255⟩,⟨l.square,255⟩⟩

/-- The tuned implementation places the quotient, remainder and all square
residue constraints inside its chord. The default invokes a separate square. -/
structure InlineSquare (b : ChipBody) (l : FormulaLayout) where
  schedule : ResidueIdentity.Schedule
  verified : schedule.check b l.squareLeaf

def inlineSquare? (d : ChipDef) (l : FormulaLayout) : Option (InlineSquare d.body l) := do
  let wide ← ResidueFold.locateWide d
  let splits ← ResidueSplit.locate d
  let fields ← (fieldSchedules d wide splits 2300 (l.square+255)).toOption
  let (_,plan) ← fields[0]?
  if valid : plan.check d.body l.squareLeaf then return ⟨plan,valid⟩ else none

private theorem inlineSquare {b : ChipBody} {l : FormulaLayout} (cert : InlineSquare b l) {w : Nat → Bool}
    (sat : b.LocalHolds w) (one : w 0=true) {s : F} (hs : Reads w 2808 s) : Reads w l.square (s*s) := by
  have h := (field_sound cert.verified one sat).2
  change natAt w l.square = (natAt w 2808 * natAt w 2808 + 0) % RecoveryJoinSplit.baseModulus at h
  change natAt w 2808 = s.val at hs
  change natAt w l.square = (s.val*s.val) % RecoveryJoinSplit.baseModulus
  rwa [Nat.add_zero,hs] at h

inductive SquareEvidence (C : ChipCircuit) (ix : PortIndex) (g : ChipGroup) (inv : Nat) (l : FormulaLayout)
  | separate (call : FieldWitness C ix g inv (sq l))
  | embedded (checked : InlineSquare g.body l)

structure Evidence (C : ChipCircuit) (ix : PortIndex) (g : ChipGroup) (inv : Nat) (l : FormulaLayout) where
  slopeDen : FieldWitness C ix g inv (mul 2553 3319)
  slopeDiff : FieldWitness C ix g inv (mul (l.start+1278) (l.start+1533))
  square : SquareEvidence C ix g inv l

private theorem mulRead {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    {ix g inv second target} (call : FieldWitness C ix g inv (mul second target))
    {s d : F} (hs : Reads (g.pinVal W inv) 2808 s) (hd : Reads (g.pinVal W inv) second d) :
    Reads (g.pinVal W inv) target (s*d) := by
  let w := g.pinVal W inv
  change natAt w 2808 = s.val at hs
  change natAt w second = d.val at hd
  change natAt w target = (s*d).val
  have h := FieldWitness.value sat layout call (show 0 < 1 by decide)
  change natAt w target = ((natAt w 2808 : F)*(natAt w second : F)).val at h
  simpa only [hs,hd,ZMod.natCast_zmod_val] using h

theorem products {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    {ix g inv l} (member : g ∈ C.groups.toList) (active : inv < g.invocations)
    (calls : Evidence C ix g inv l) : Products l (g.pinVal W inv) := by
  refine ⟨fun _ _ => mulRead sat layout calls.slopeDen,?_,fun _ _ => mulRead sat layout calls.slopeDiff⟩
  intro s hs
  cases calls.square with
  | embedded ok => exact inlineSquare ok (C.frameHolds_of_checkedPlacement layout sat member active) sat.1.2.2.1 hs
  | separate call =>
    let w := g.pinVal W inv
    have h := FieldWitness.value sat layout call (show 0 < 1 by decide)
    change natAt w 2808 = s.val at hs
    change natAt w l.square = (s*s).val
    change natAt w l.square = ((natAt w 2808 : F)*(natAt w 2808 : F)).val at h
    simpa only [hs,ZMod.natCast_zmod_val] using h

theorem placed {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    {ix g inv l} (member : g ∈ C.groups.toList) (active : inv < g.invocations)
    (calls : Evidence C ix g inv l) {c : Controls} (control : c.check g.body) (slope : slopeGates g.body c)
    {out} (formula : l.check c g.body out) {p q : RecoveryJoinSplit.Point} (hp : p.onCurve) (hq : q.onCurve)
    (input : InputPoints (g.pinVal W inv) (coordinates p) (coordinates q)) (k : Fin 510) :
    parity (g.pinVal W inv) (out[k.val]?.getD #[]).toList = coordBit (coordinates (p.add q)) k :=
  sound (C.frameHolds_of_checkedPlacement layout sat member active) sat.1.2.2.1 control slope formula hp hq input
    (products sat layout member active calls) k

def invocation? {C : ChipCircuit} (ix : PortIndex) (g : ChipGroup) (inv : Nat) (l : FormulaLayout)
    (uses : Array ChildUse) (mulCert : CertifiedArithmetic C .mul) (sqCert : CertifiedArithmetic C .square)
    (embedded : Option (InlineSquare g.body l)) : Option (Evidence C ix g inv l) := do
  let den ← fieldWitness? ix g inv uses (mul 2553 3319) mulCert
  let dx ← fieldWitness? ix g inv uses (mul (l.start+1278) (l.start+1533)) mulCert
  let sqr ← match embedded with
    | some e => pure (.embedded e)
    | none => SquareEvidence.separate <$> fieldWitness? ix g inv uses (sq l) sqCert
  return ⟨den,dx,sqr⟩

end Ironwood.R1CS.Circuit.JoinSplit.ChordFrame
