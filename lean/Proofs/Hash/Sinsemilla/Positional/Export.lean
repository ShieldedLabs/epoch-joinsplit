import Proofs.Hash.Sinsemilla.Positional.Domain
import Proofs.Hash.Poseidon.ExportTrace

namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts
open RecoveryBlake2 ParameterCheck PoseidonProof
open RecoveryJoinSplit (Point)
open Function
set_option maxRecDepth 8192
attribute [local irreducible] RecoveryJoinSplit.Orchard.parameters

def Global (C : ChipCircuit) (P : Witness C.numWords → Prop) : Prop :=
  ∀ {pub W}, C.Satisfies pub W → checkFramePlacement C.numPackets 0 C.groups.toList → P W

structure ChordFamily (C : ChipCircuit) where
  member : GroupMember C
  chip : ChipDef
  c : ChordFrame.Controls
  l : ChordFrame.FormulaLayout
  controls : c.check member.group.body
  slope : ChordFrame.slopeGates member.group.body c
  formula : l.check c member.group.body chip.output

def registerChord (C : ChipCircuit) (defs : Array ChipDef) : Option (ChordFamily C) := do
  let m ← groupByName C "jsChord"
  let d ← defs.find? (fun d => d.body.name == "jsChord")
  let c ← ChordFrame.Controls.locate m.group.body
  let l ← ChordFrame.FormulaLayout.locate c {d with body := m.group.body}
  if h : c.check m.group.body && ChordFrame.slopeGates m.group.body c && l.check c m.group.body d.output then
    let facts := (Bool.and_eq_true_iff.mp h).imp_left Bool.and_eq_true_iff.mp
    return ⟨m,d,c,l,facts.1.1,facts.1.2,facts.2⟩
  else none

private def guardedChord? {C : ChipCircuit} (ix fieldIx : PortIndex) (f : ChordFamily C)
    (mul : PointFrame.CertifiedArithmetic C .mul) (sqr : PointFrame.CertifiedArithmetic C .square)
    (embedded : Option (ChordFrame.InlineSquare f.member.group.body f.l)) (fieldUses : Array ChildUse)
    (g : ChipGroup) (inv acc entry : Nat) (raw : ChildUse) : Option (PLift (Global C (fun W =>
      ∀ p q : Point, p.onCurve → q.onCurve → PointAt (g.pinVal W inv) acc p → PointAt (g.pinVal W inv) entry q →
        PointAt (g.pinVal W inv) raw.site.retPin (p.add q) ∧ (p≠q ∨ p=.identity)))) := do
  let u := {raw with parent := g,parentIndex := inv,child := f.member.group,definition := f.chip}
  let calls ← ChordFrame.invocation? fieldIx f.member.group u.childIndex f.l fieldUses mul sqr embedded
  if bound : u.childIndex < f.member.group.invocations then
    if link : chord C ix acc entry u then
      return ⟨fun sat layout _ _ hp hq p q =>
        ⟨chordSum (use := u) (c := f.c) (l := f.l) sat layout link f.member.member bound calls
          (by change f.c.check f.member.group.body; exact f.controls)
          (by change ChordFrame.slopeGates f.member.group.body f.c; exact f.slope)
          (by change f.l.check f.c f.member.group.body f.chip.output; exact f.formula) hp hq p q,
          chordGuard sat layout link f.member.member bound f.controls hp hq p q⟩⟩
  none

def chordProof? {C : ChipCircuit} (ix fieldIx : PortIndex) (f : ChordFamily C)
    (mul : PointFrame.CertifiedArithmetic C .mul) (sqr : PointFrame.CertifiedArithmetic C .square)
    (embedded : Option (ChordFrame.InlineSquare f.member.group.body f.l)) (fieldUses : Array ChildUse)
    (g : ChipGroup) (inv acc entry : Nat) (raw : ChildUse) : Option (PLift (Global C (fun W =>
      ∀ p q : Point, p.onCurve → q.onCurve → PointAt (g.pinVal W inv) acc p → PointAt (g.pinVal W inv) entry q →
        PointAt (g.pinVal W inv) raw.site.retPin (p.add q)))) := do
  let cert ← guardedChord? ix fieldIx f mul sqr embedded fieldUses g inv acc entry raw
  return ⟨fun sat layout p q hp hq a b => (cert.down sat layout p q hp hq a b).1⟩

end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts
