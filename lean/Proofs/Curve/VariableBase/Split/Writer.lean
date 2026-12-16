import Proofs.Curve.VariableBase.Split.Arithmetic

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourSplit.Writer
open PackedAdder Reduction BinaryWords Integer PointFrame PointSelectors
open PoseidonProof (natAt)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def flagGates (f : Flags) (b : ChipBody) (e z : Nat) :=
  f.a.checkLeaves b (zeroBits 388) && f.b.checkLeaves b (zeroBits 454) &&
  gateAt b e [453] [452] [z] && gateAt b (e+64) [z] f.a.output [z+64] &&
  gateAt b (e+65) [519] [518] [z+65] && gateAt b (e+129) [z+65] f.b.output [z+129] &&
  gateAt b (e+130) [z+64] [z+129] [z+130]

theorem notBoth {f b e z w} (ok : flagGates f b e z) (sat : b.LocalHolds w)
    (unit : w 0=true) (valid : Scalar w) : w (z+130)=false := by
  simp only [flagGates,Bool.and_eq_true,and_assoc] at ok
  obtain ⟨ta,tb,goA,zeroA,goB,zeroB,both⟩ := ok
  have a := ProductTree.matches_sound sat ta
  have b := ProductTree.matches_sound sat tb
  have t := gateAt_sound goA sat
  have u := gateAt_sound goB sat
  have x := gateAt_sound zeroA sat
  have y := gateAt_sound zeroB sat
  have kill := gateAt_sound both sat
  simp only [parity,Bool.xor_false] at t u x y kill
  rw [←kill,←x,←y,←t,←u,a,b]
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [Bool.and_eq_true] at h
  exact valid.nonzero ⟨partZero unit h.1.1.1 h.1.1.2 h.1.2,partZero unit h.2.1.1 h.2.1.2 h.2.2⟩

def Finish (b : ChipBody) (s : BinaryWords.Cursor) :=
  ∀ w, w 0=true → Scalar w → Trace b w s → ∃ z, Agree 520 w z ∧ b.LocalHolds z

def finish? (b : ChipBody) (s : BinaryWords.Cursor) : Option (PLift (Finish b s)) := do
  let c := truncated b s.gate
  let data ← sides c
  let a ← FourInteger.reduce c data.after data.pos
  let d ← FourInteger.reduce c a.after data.neg
  let e := s.gate+255
  let z := s.pin
  let g := truncated b (e+131)
  let flags : Flags := ⟨←ProductTree.locate g (e+1) (zeroBits 388),←ProductTree.locate g (e+66) (zeroBits 454)⟩
  if ok : equalWhen b s.gate 0 a.remPin d.remPin ∧ Forward.check b e z 131 ∧
      flagGates flags g e z ∧ gateAt b (e+131) [0] [z+130] [] ∧
      (List.range (64*b.packets-(e+132))).all (fun i => gateAt b (e+132+i) [] [] [])=true then
    return ⟨by
      intro w one valid tr
      obtain ⟨eq,run,flag,no,pad⟩ := ok
      obtain ⟨space,u,ku,prev⟩ := tr
      obtain ⟨v,kv,tests⟩ := Forward.complete run u
      have stable := agree_trans ku (agree_lower kv space)
      have sat := prev v kv
      have vc : c.LocalHolds v := prefixHolds sat
      have unit := (stable 0 (by decide)).symm.trans one
      have scalar := transport stable valid
      have same : natAt v a.remPin=natAt v d.remPin := by
        rw [a.meaning v vc unit,d.meaning v vc unit,data.positive v vc unit,data.negative v vc unit]
        exact residues scalar _ rfl
      have equal := equalWhen_complete (w:=v) eq (fun _ => BitVec.eq_of_toNat_eq same)
      have done : PrefixHolds b v (e+131) := by
        intro i hi
        by_cases old : i<s.gate
        · exact sat i old
        by_cases below : i<e
        · exact (show s.gate+(i-s.gate)=i by omega) ▸ equal _ (by omega)
        · exact (show e+(i-e)=i by omega) ▸ tests v (fun _ _ => rfl) _ (by omega)
      have last := notBoth flag (prefixHolds done) unit scalar
      refine ⟨v,stable,fun i => ?_⟩
      change HoldsAt b v i.val
      by_cases lo : i.val<e+131
      · exact done _ lo
      by_cases endGate : i.val=e+131
      · rw [endGate]
        apply (gateAt_iff no v).mpr
        simp [parity,last]
      · have gate := List.all_eq_true.mp pad (i.val-(e+132)) (List.mem_range.mpr (by omega))
        rw [show e+132+(i.val-(e+132))=i.val by omega] at gate
        exact (gateAt_iff gate v).mpr rfl⟩
  else none

def Program (b : ChipBody) := ∀ w, w 0=true → Scalar w → ∃ v, Agree 520 w v ∧ b.LocalHolds v

/-- Separate the three divisions from runs where every gate has a fresh bit.
The two final assertions use the independently proved scalar relation. -/
def program? (b : ChipBody) : Option (PLift (Program b)) := do
  let start : BinaryWords.Cursor := ⟨0,520⟩
  let x ← FourInteger.constMul b start (pins 1 255) lambda 251
  let data ← sides b
  let a := after data.after
  let d := after a
  let last ← finish? b d
  if ok : forward b start x.after ∧ division b x.after x.bus ∧
      forward b (after x.after) data.after ∧ division b data.after data.pos ∧ division b a data.neg then
    return ⟨by
      intro w one valid
      obtain ⟨first,m,steps,pos,neg⟩ := ok
      have init : Trace b w start := ⟨le_rfl,w,fun _ _ => rfl,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
      have scale := (init.next first).reduce one m
      have left := (scale.next steps).reduce one pos
      exact last.down _ one valid (left.reduce one neg)⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourSplit.Writer
