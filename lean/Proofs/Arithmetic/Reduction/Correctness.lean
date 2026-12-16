import Proofs.Arithmetic.Reduction.Plan
import Proofs.Hash.Blake2b.Records

namespace Ironwood.R1CS.Circuit.JoinSplit.Reduction
open PackedAdder

set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def endState (p : Nat) := finish (recipe p) start

structure Checks (d : ChipDef) (p : Nat) : Prop where
  top : (List.finRange 3).all (fun i => gateAt d.body i.val [0] [1026+i.val] [])
  ops : checkOps d.body (recipe p) start
  coeff : (lastReg (endState p)).coeff = ⟨p,1⟩
  width : (lastReg (endState p)).pins.size = 513
  reconstruction : recon d.body (endState p)
  canon : Canonical.check d.body ((endState p).gate+513) 771 (endState p).pin p
  pad : padding d.body (endState p)
  output : checkOut d

theorem checks {d p} (h : check d p) : Checks d p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨top,ops⟩,coeff,width⟩,reconstruction⟩,canon⟩,pad⟩,output⟩ := h
  exact ⟨top,ops,coeff,width,reconstruction,canon,pad,output⟩

attribute [local irreducible] recipe

private theorem nonempty (ops : List Op) (s : Cursor) (h : 0 < s.regs.size) :
    0 < (finish ops s).regs.size := by
  induction ops generalizing s with
  | nil => exact h
  | cons o os ih => exact ih _ (by simp [Cursor.next])

private theorem last_mem (s : Cursor) (h : 0 < s.regs.size) : lastReg s ∈ s.regs := by
  simp only [lastReg,Array.back!,getElem!_pos s.regs (s.regs.size-1) (by omega),Array.getElem_mem]

theorem final_member (p : Nat) : lastReg (endState p) ∈ (endState p).regs :=
  last_mem _ (nonempty (recipe p) start (by decide))

theorem wide_bit (w : Nat → Bool) (i : Nat) :
    parity w (padded 1 512 i) = (dividend w).testBit i := by
  simp only [dividend,BitVec.testBit_toNat]
  by_cases hi : i < 512
  · rw [decode_bit _ _ hi]; simp [padded,hi,consecutive]
  · rw [BitVec.getLsbD_of_ge _ i (by omega)]; simp [padded,hi,parity]

private theorem reconstruct_reg {reg : Reg} {d : ChipBody} {p q r : Nat} {w e}
    (holds : Denotes reg w q r) (c : reg.coeff = ⟨p,1⟩) (width : reg.pins.size = 513)
    (reconstruction : (List.finRange 513).all (fun i => gateAt d (e+i.val) [0] (padded 1 512 i.val ++ reg.bit i.val) []))
    (sat : d.LocalHolds w) (unit : w 0 = true) : dividend w = p*q+r := by
  have coeff : reg.val q r = p*q+r := by simp [Reg.val,c,Linear.eval]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← coeff,← holds i,← wide_bit]
  by_cases hi : i < 513
  · have eq := gateAt_sound (List.all_eq_true.mp reconstruction ⟨i,hi⟩ (List.mem_finRange _)) sat
    have cancel (xs ys : List Nat) : parity w (xs++ys) = (parity w xs ^^ parity w ys) := by
      induction xs with
      | nil => simp [parity]
      | cons x xs ih => simp [parity,ih]
    simpa [parity,unit,cancel] using eq
  · simp [padded,show ¬i < 512 by omega,parity,Reg.outside reg w (i := i) (by omega)]

theorem reconstruct {d : ChipDef} {p w} (cs : Checks d p) (sat : d.body.LocalHolds w) (unit : w 0 = true) :
    dividend w = p*quotient w + remainder w :=
  reconstruct_reg (valid_finish sat unit (q := quotient w) (r := remainder w)
    (decode w (consecutive 513) 258).isLt (decode w (consecutive 771) 255).isLt
    (recipe p) start (start_valid w) cs.ops _ (final_member p)) cs.coeff cs.width cs.reconstruction sat unit

/-- Any satisfying packed reducer assignment contains the Euclidean quotient
and the canonical remainder of its full 512-bit input. -/
theorem sound {d : ChipDef} {p w} (h : check d p) (small : p ≤ 2^255) (sat : d.body.LocalHolds w)
    (unit : w 0 = true) : quotient w = dividend w / p ∧ remainder w = dividend w % p := by
  have cs := checks h
  have exactSum := reconstruct cs sat unit
  have hr : remainder w < p := Canonical.sound sat unit small cs.canon
  rw [exactSum,Nat.mul_add_div (by omega : p > 0),Nat.div_eq_of_lt hr,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hr]
  exact ⟨rfl,rfl⟩

/-- Attach the reduction theorem to the already certified PRF input and a
physically active instance of the packed reducer. -/
theorem expandSeedMod {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    (c : RecoveryBlake2.Calls) (member : c.group ∈ C.groups.toList) (body : c.group.body = c.chip.body)
    (chip : RecoveryBlake2.check c.chip) {ix} (active : c.first+c.lastIndex < c.group.invocations)
    (ok : c.checkCalls C ix) (r : RecoveryBlake2.Reducer) (out : r.check c C ix)
    (d : ChipDef) (p : Nat) (frame : r.group.body = d.body) (used : r.group ∈ C.groups.toList)
    (within : r.invocation < r.group.invocations) (checked : check d p) (small : p ≤ 2^255) :
    remainder (r.group.pinVal W r.invocation) =
      RecoveryJoinSplit.expandSeed (Epoch.Certified.Action.readBytes (fun j => RecoveryBlake2.eval W (c.record.seed j)) 0 32)
        c.record.tag (Epoch.Certified.Action.readBytes (fun j => RecoveryBlake2.eval W (c.record.data j)) 0 c.record.size).toArray % p := by
  have satLocal := C.frameHolds_of_checkedPlacement layout sat used within
  rw [frame] at satLocal
  rw [(sound checked small satLocal sat.1.2.2.1).2]
  exact congrArg (· % p) (RecoveryBlake2.expandSeedInput sat layout c member body chip active ok r out)

end Ironwood.R1CS.Circuit.JoinSplit.Reduction
