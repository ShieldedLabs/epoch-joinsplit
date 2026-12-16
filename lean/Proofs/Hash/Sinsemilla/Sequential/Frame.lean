import Proofs.Hash.Sinsemilla.Sequential.Controls
import Proofs.Curve.Addition.Chord.ChildWitness

namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
open PackedAdder PointSelectors PointFrame ResidueIdentity Reduction
open PoseidonProof (natAt)
open RecoveryJoinSplit.PallasGroup
open RecoveryJoinSplit.PointAddition (formula)
open RecoveryJoinSplit (baseModulus)
local instance : Fact baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
local instance : NeZero baseModulus := ⟨by decide⟩
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

def squareLeaf : Leaf := ⟨.square ⟨3315,255⟩,[],⟨4081,255⟩,⟨4336,255⟩⟩
def formulaPin (k : Nat) := if k < 255 then 29503+k else 30780+(k-255)

def slopeCheck (b : ChipBody) (c : Controls) :=
  FieldSub.check b 765 766 256 2293 2549 baseModulus &&
  FieldSub.check b 1276 511 1 2804 3060 baseModulus &&
  Canonical.check b 1787 3315 3570 baseModulus &&
  (List.range 255).all fun i => gateAt b (2044+i) (ResidueMajority.inv c.xx.output) [3826+i,2549+i] []

def tailCheck (b : ChipBody) (c : Controls) :=
  FieldSub.check b 27072 4336 1 28736 28992 baseModulus &&
  FieldSub.check b 27583 28992 511 29247 29503 baseModulus &&
  FieldSub.check b 28094 1 29503 29758 30014 baseModulus &&
  FieldSub.check b 28605 30269 256 30524 30780 baseModulus &&
  (List.range 510).all (fun i => mux b (29116+i) (31035+i)
    (ResidueMajority.inv c.xx.output) [1021+i] [formulaPin i]) &&
  Forward.check b 29116 31035 510 &&
  (List.range (64*b.packets-29626)).all fun i => gateAt b (29626+i) [] [] []

structure Frame (b : ChipBody) where
  c : Controls
  control : c.check b
  slope : slopeCheck b c
  square : Schedule
  checked : square.check b squareLeaf
  tail : tailCheck b c

def frame? (d : ChipDef) : Option (Frame d.body) := do
  let c ← controls? d.body
  let wide ← ResidueFold.locateWide d
  let splits ← ResidueSplit.locate d
  let fields ← (fieldSchedules d wide splits 2299 4591).toOption
  let (_,s) ← fields[0]?
  if h : slopeCheck d.body c.val ∧ s.check d.body squareLeaf ∧ tailCheck d.body c.val then
    return ⟨c.val,c.property,h.1,s,h.2.1,h.2.2⟩
  else none

structure Products (w : Nat → Bool) : Prop where
  den : ∀ s d : F, Reads w 3315 s → Reads w 3060 d → Reads w 3826 (s*d)
  diff : ∀ s d : F, Reads w 3315 s → Reads w 30014 d → Reads w 30269 (s*d)

theorem flag {b : ChipBody} {c : Controls} (ok : c.check b)
    {w : Nat → Bool} (one : w 0=true) (sat : PrefixHolds b w 508)
    {p t : G} (a : PointAt w 1 (forget p)) (u : PointAt w 511 (forget t)) :
    parity w (ResidueMajority.inv c.xx.output) = true ↔ (xy p).1 ≠ (xy t).1 := by
  simp only [Controls.check,Bool.and_eq_true,and_assoc] at ok
  rw [ResidueMajority.eval_inv w one,ProductTree.matchesPrefix sat ok.2.2.2.1 ok.1,
    equal_sound w one,Bool.not_eq_true',decide_eq_false_iff_not]
  exact not_congr (PointFrame.same a.reads.1 u.reads.1)

theorem frameSound {b : ChipBody} (f : Frame b) {w : Nat → Bool}
    (one : w 0=true) (sat : b.LocalHolds w) (prod : Products w)
    {p t : G} (ht : t≠0) (a : PointAt w 1 (forget p)) (u : PointAt w 511 (forget t))
    (d : PointAt w 1021 (forget (t+t))) :
    allowed p t ∧ PointAt w 31035 (forget (p+t)) := by
  have size : 765 ≤ 64 * b.packets := by
    have h := f.control
    simp only [Controls.check,Bool.and_eq_true,and_assoc] at h
    have e := h.2.2.2.2.2.2.2.2.2.2
    simp only [gateAt,Bool.and_eq_true,decide_eq_true_eq] at e
    omega
  have prior : PrefixHolds b w 765 := fun i hi => sat ⟨i,by omega⟩
  have lo : PrefixHolds b w 508 := fun i hi => prior i (by omega)
  have ctrl := (assertions f.control one a u d lo (fun i hi => prior _ (by omega))).mp
    ⟨prior 508 (by decide),prior 763 (by decide),prior 764 (by decide)⟩
  have act := flag f.control one lo a u
  have h := f.slope
  simp only [slopeCheck,Bool.and_eq_true,and_assoc] at h
  obtain ⟨dy,dx,canon,eq⟩ := h
  have num := PointFrame.sub sat one dy u.reads.2 a.reads.2
  have den := PointFrame.sub sat one dx u.reads.1 a.reads.1
  let s : F := (⟨_,Canonical.sound sat one (by decide) canon⟩ : RecoveryJoinSplit.Base)
  have hs : Reads w 3315 s := rfl
  have slope : (xy p).1 ≠ (xy t).1 → s * ((xy t).1-(xy p).1) = (xy t).2-(xy p).2 := by
    intro ne
    have mul := prod.den s _ hs den
    apply Fin.ext
    refine mul.symm.trans (Eq.trans (congrArg BitVec.toNat ?_) num)
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have e := gateAt_sound (List.all_eq_true.mp eq i (List.mem_range.mpr hi)) sat
    rw [act.mpr ne] at e
    simp only [Canonical.value,decode_bit _ _ hi,consecutive,parity,Bool.xor_false,Bool.true_and] at e ⊢
    revert e
    cases w (3826+i) <;> cases w (2549+i) <;> decide
  let answer := if (xy p).1=(xy t).1 then xy (t+t) else formula (xy p) (xy t) s
  have result := (stepExact p t ht answer).mp ⟨s,ctrl,slope,rfl⟩
  have sq : Reads w 4336 (s*s) := by
    have sq := (field_sound f.checked one sat).2
    change natAt w 4336 = (natAt w 3315 * natAt w 3315 + 0) % baseModulus at sq
    change natAt w 3315 = s.val at hs
    change natAt w 4336 = (s.val*s.val) % baseModulus
    rwa [Nat.add_zero,hs] at sq
  have tail := f.tail
  simp only [tailCheck,Bool.and_eq_true,and_assoc] at tail
  obtain ⟨sx,xu,xrx,py,bits,_⟩ := tail
  have rx := PointFrame.sub sat one xu (PointFrame.sub sat one sx sq a.reads.1) u.reads.1
  have ry := PointFrame.sub sat one py (prod.diff s _ hs (PointFrame.sub sat one xrx a.reads.1 rx)) a.reads.2
  refine ⟨result.1,fun k => ?_⟩
  have bit : w (formulaPin k.val) = coordBit (formula (xy p) (xy t) s) k := by
    by_cases low : k.val<255
    · simpa [formulaPin,coordBit,low,formula,xy] using readBit rx low
    · simpa [formulaPin,coordBit,low,formula,xy] using readBit ry (show k.val-255<255 by omega)
  have m := mux_sound b sat (List.all_eq_true.mp bits k.val (List.mem_range.mpr k.isLt))
  simp only [parity,Bool.xor_false,bit,d k] at m
  change w (31035+k.val) = coordBit (xy (p+t)) k
  rw [m,←result.2]
  by_cases e : (xy p).1 = (xy t).1
  · rw [ite_eq_right (mt act.mp (not_not.mpr e))]
    unfold answer; rw [ite_eq_left e]; rfl
  · rw [ite_eq_left (act.mpr e)]
    simp [answer,e]

end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
