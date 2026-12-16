import Proofs.Transaction.Assembly.PrivateValues
import Proofs.Transaction.Notes.PrivatePointWitness

namespace Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
open RecoveryJoinSplit PoseidonProof PointFrame Reduction PackedAdder PositionalPorts
local instance : NeZero baseModulus := ⟨by decide⟩

theorem pointData {site : PrivatePoint.Site} {w : Nat → Bool} {p : Point} (raw : ∀ k<512, w (site.x+k)=coordinate p k)
    (curve : p.onCurve) (finite : site.allowIdentity=false → p≠.identity) : PrivatePoint.Valid site w p := by
  let xy := PointAddition.coordinates p
  have small (a : PointAddition.F) : a.val<2^255 := (ZMod.val_lt _).trans (by decide)
  have x {k : Nat} (hk : k<256) : w (site.x+k)=xy.1.val.testBit k := by
    simpa only [coordinate,ite_eq_left hk] using raw k (by omega)
  have y {k : Nat} (hk : k<256) : w (site.y+k)=xy.2.val.testBit k := by
    simpa only [coordinate,ite_eq_right (by omega : ¬256+k<256),PrivatePoint.Site.y,Nat.add_assoc,Nat.add_sub_cancel_left] using raw (256+k) (by omega)
  exact ⟨(x (by decide)).trans (Nat.testBit_lt_two_pow (small _)),(y (by decide)).trans (Nat.testBit_lt_two_pow (small _)),
    readsOfBits (fun _ hi => x (by omega)),readsOfBits (fun _ hi => y (by omega)),curve,finite⟩

theorem inputGd {g : RootGroups} {t j w} (raw : InputValues g.pins t j w) (valid : (t.inputs j).toOpening.valid) :
    PrivatePoint.Valid VariableBase.inputGd w (t.inputs j).gd :=
  pointData (fun k hk => raw 2 k hk) valid.1 (fun _ => valid.2)

theorem outputGd {g : RootGroups} {s t j w} (raw : OutputValues g.pins s t j w) (valid : (t.outputs j).toOpening.valid) :
    PrivatePoint.Valid NoteInput.outputGd w (t.outputs j).gd :=
  pointData (fun k hk => raw 1 k hk) valid.1 (fun _ => valid.2)

theorem outputPk {g : RootGroups} {s t j w} (raw : OutputValues g.pins s t j w) (curve : (t.outputs j).pk.onCurve) :
    PrivatePoint.Valid NoteInput.outputPk w (t.outputs j).pk :=
  pointData (fun k hk => raw 2 k hk) curve (fun h => nomatch h)

/-- All private operand bits lie outside this scratch range. The production
constructor fills only the point checks, preserving every other caller bus. -/
def clear {n} (bus : Fin n → BusWriter.Region) (lo hi : Nat) :=
  (List.finRange n).all fun i => decide ((bus i).start+(bus i).width≤lo ∨ hi≤(bus i).start)

theorem clearPin {n bus lo hi} (ok : @clear n bus lo hi) (i : Fin n) {k} (hk : k<(bus i).width) :
    (bus i).start+k<lo ∨ hi≤(bus i).start+k := by
  have a := of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_finRange i))
  omega

end Ironwood.R1CS.Circuit.JoinSplit.TransferInputs

namespace Ironwood.R1CS.Circuit.JoinSplit.PrivatePoint
open RecoveryJoinSplit Reduction

theorem splice {s : Site} {b : ChipBody} (wr : Writer s b) (w : Nat → Bool) (unit : w 0=true)
    {p : Point} (raw : Valid s w p) (prior : ∀ z, Agree (s.x+512) w z → PrefixHolds b z s.gate) :
    ∃ u, (∀ a, a<s.x+512 ∨ s.x+3066≤a → u a=w a) ∧ ∀ z, Agree (s.x+3066) u z →
      PrefixHolds b z (s.plusGate+1023) ∧ Products s p z := by
  obtain ⟨v,keep,accept⟩ := complete wr w unit raw prior
  let u := fun a => if a<s.x+3066 then v a else w a
  refine ⟨u,fun a outside => ?_,fun z next => accept z (fun a ha => ?_)⟩
  · rcases outside with lo|hi
    · simpa [u,show a<s.x+3066 by omega] using (keep a lo).symm
    · simp [u,show ¬a<s.x+3066 by omega]
  · simpa [u,ha] using next a ha

end Ironwood.R1CS.Circuit.JoinSplit.PrivatePoint
