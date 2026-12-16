import Proofs.Compiler.Placement.Frames

namespace Ironwood.R1CS

private def groupForms (s : Side) (r : Nat) (k : Fin 64) (gs : List ChipGroup) (acc : BitForm) :=
  gs.foldl (fun a g => a ++ g.laneForm s r k) acc

private theorem beforeRange {gs : List ChipGroup} {n low r} (ok : checkFramePlacement n low gs)
    (before : r<low) (s : Side) (k : Fin 64) (acc : BitForm) : groupForms s r k gs acc=acc := by
  induction gs generalizing low acc with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ok
    have lt := Nat.lt_of_lt_of_le before (of_decide_eq_true h)
    have after : r<g.packetEnd := Nat.lt_of_lt_of_le lt (Nat.le_add_right ..)
    change groupForms s r k gs (acc++g.laneForm s r k)=_
    rw [ih t after]
    simp [ChipGroup.laneForm,lt]

/-- A packet in the actual sorted schedule has either zero contributors or
one frame group, simultaneously on all matrix sides and lanes. -/
private theorem packetAt {n low : Nat} {gs : List ChipGroup} (ok : checkFramePlacement n low gs) (r : Nat) :
    (∀ s k, groupForms s r k gs #[]=#[]) ∨
    ∃ g ∈ gs, g.packetBase≤r ∧ r<g.packetEnd ∧ ∀ s k, groupForms s r k gs #[]=g.laneForm s r k := by
  induction gs generalizing low with
  | nil => exact Or.inl (fun _ _ => rfl)
  | cons g gs ih =>
    obtain ⟨_,tail⟩ := Bool.and_eq_true_iff.mp ok
    by_cases own : g.packetBase≤r ∧ r<g.packetEnd
    · exact Or.inr ⟨g,by simp,own.1,own.2,fun s k => by
        change groupForms s r k gs (#[]++g.laneForm s r k)=_
        rw [beforeRange tail own.2,Array.empty_append]⟩
    have none (s k) : g.laneForm s r k=#[] := by
      by_cases before : r<g.packetBase
      · simp [ChipGroup.laneForm,before]
      · have past : g.packetEnd≤r := by omega
        have inactive : g.invocations≤(r-g.packetBase)/g.body.packets := by
          apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
          unfold ChipGroup.packetEnd at past
          change g.invocations*g.body.packets ≤ r-g.packetBase
          omega
        simp [ChipGroup.laneForm,before,Nat.not_lt.mpr inactive]
    have skip (s k) : groupForms s r k (g::gs) #[]=groupForms s r k gs #[] := by
      change groupForms s r k gs (#[]++g.laneForm s r k)=_
      rw [none,Array.empty_append]
    rcases ih tail with gap|⟨g',member,lo,hi,on⟩
    · exact Or.inl (fun s k => (skip s k).trans (gap s k))
    · exact Or.inr ⟨g',List.mem_cons_of_mem _ member,lo,hi,fun s k => (skip s k).trans (on s k)⟩

/-- The reverse placement implication. Satisfying local gates at each frame
invocation imply every packed global A/B/C equation, including unused packets. -/
theorem ChipCircuit.gates_of_checkedFrames (C : ChipCircuit) (W : Witness C.numWords)
    (checked : checkFramePlacement C.numPackets 0 C.groups.toList)
    (localGates : ∀ g ∈ C.groups.toList, ∀ i < g.invocations, g.body.LocalHolds (g.pinVal W i))
    (r : Fin C.numPackets) :
    evalPacketRow W (C.toInstance.a r) &&& evalPacketRow W (C.toInstance.b r) = evalPacketRow W (C.toInstance.c r) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let k : Fin 64 := ⟨j,hj⟩
  rw [BitVec.getLsbD_and]
  change ((evalPacketRow W (C.toInstance.a r)).getLsbD k.val && (evalPacketRow W (C.toInstance.b r)).getLsbD k.val) =
    (evalPacketRow W (C.toInstance.c r)).getLsbD k.val
  rw [evalPacketRow_getLsbD,evalPacketRow_getLsbD,evalPacketRow_getLsbD]
  change (evalBitForm W (C.groups.foldl (fun acc g => acc ++ g.laneForm .a r.val k) #[]) &&
    evalBitForm W (C.groups.foldl (fun acc g => acc ++ g.laneForm .b r.val k) #[])) =
    evalBitForm W (C.groups.foldl (fun acc g => acc ++ g.laneForm .c r.val k) #[])
  simp only [←Array.foldl_toList]
  change (evalBitForm W (groupForms .a r.val k C.groups.toList #[]) &&
    evalBitForm W (groupForms .b r.val k C.groups.toList #[])) = evalBitForm W (groupForms .c r.val k C.groups.toList #[])
  rcases packetAt checked r.val with empty | ⟨g,member,lower,upper,forms⟩
  · rw [empty .a k,empty .b k,empty .c k]
    rfl
  · let rel := r.val-g.packetBase
    have active : rel/g.body.packets<g.invocations :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by unfold ChipGroup.packetEnd at upper;change r.val-g.packetBase<g.invocations*g.body.packets;omega)
    have bounded : rel%g.body.packets<g.body.packets := Nat.mod_lt _ (Nat.two_pow_pos _)
    let e : Fin (64*g.body.packets) := ⟨64*(rel%g.body.packets)+k.val,by omega⟩
    have value (s : Side) : evalBitForm W (groupForms s r.val k C.groups.toList #[])=
        g.body.evalLocal s (g.pinVal W (rel/g.body.packets)) e.val := by
      rw [forms s k]
      simp only [ChipGroup.laneForm,Nat.not_lt.mpr lower,↓reduceIte]
      change evalBitForm W (if rel/g.body.packets<g.invocations then _ else _) = _
      rw [ite_eq_left active]
      exact evalBitForm_map_pinRef ..
    rw [value .a,value .b,value .c]
    exact localGates _ member _ active e

end Ironwood.R1CS
