import Proofs.Transaction.Membership.Placement

namespace Ironwood.R1CS.Circuit.JoinSplit.Path

private theorem onReferences {C p s t W} (tree : Placed C p s t W) (side : Fin 2) (sig : BusBit) :
    (sig.refs ⟨p.path,p.hash⟩ side.val).foldl (fun a r => a ^^ W.bit r.word r.bit) false=false := by
  let c := tree.copies side
  cases sig with
  | digest j k => simpa [BusBit.refs,ChipGroup.pinVal] using c.returned j k
  | payload j k =>
    cases j using Fin.cases with
    | zero =>
      simp only [BusBit.refs,Fin.val_zero,↓reduceIte]
      by_cases lo : k.val<255
      · simpa [lo,ChipGroup.pinVal] using c.oldCmx ⟨k.val,by omega⟩
      by_cases edge : k.val=255
      · simpa [lo,edge,ChipGroup.pinVal] using c.oldCmx ⟨255,by decide⟩
      let b : Fin 256 := ⟨k.val-256,by omega⟩
      have shift : 256+b.val=k.val := by dsimp [b];omega
      by_cases last : k.val<511
      · have low : b.val<255 := by dsimp [b];omega
        simpa [lo,edge,last,low,shift,ChipGroup.pinVal,b] using c.oldRho b
      · have high : ¬b.val<255 := by dsimp [b];omega
        simpa [lo,edge,last,high,shift,ChipGroup.pinVal,b] using c.oldRho b
    | succ j =>
      simp only [BusBit.refs,Fin.val_succ,Nat.add_one_ne_zero,Nat.add_one_sub_one,↓reduceIte]
      by_cases lo : k.val<256
      · simpa [lo,ChipGroup.pinVal] using c.first j ⟨k.val,lo⟩
      let b : Fin 256 := ⟨k.val-256,by omega⟩
      have shift : 256+b.val=k.val := by dsimp [b];omega
      simpa [lo,shift,b,ChipGroup.pinVal,Bool.xor_assoc] using c.second j b

/-- Every physical payload or digest copy lane between a path and any of its
33 hash invocations evaluates to zero in the constructed packed witness. -/
theorem Placed.copyLane {C p s t W} (tree : Placed C p s t W) (side : Fin 2) (port : PathPortIndex)
    (checks : checkPorts C ⟨p.path,p.hash⟩ side.val port) (sig : BusBit) :
    let lane := port (sig.refs ⟨p.path,p.hash⟩ side.val)
    lane.port<C.numPorts ∧ evalBitForm W ((C.ports[lane.port]?.getD default).toPacketRow lane.lane)=false := by
  let groups := (⟨p.path,p.hash⟩ : TreeGroups)
  let refs := sig.refs groups side.val
  have h : portHolds C (port refs) refs := by
    cases sig with
    | payload j k => exact List.all_eq_true.mp ((Bool.and_eq_true_iff.mp (List.all_eq_true.mp checks j (List.mem_finRange j))).1) k (List.mem_finRange k)
    | digest j k => exact List.all_eq_true.mp ((Bool.and_eq_true_iff.mp (List.all_eq_true.mp checks j (List.mem_finRange j))).2) k (List.mem_finRange k)
  obtain ⟨active,eqn⟩ := of_decide_eq_true h
  refine ⟨active,?_⟩
  unfold evalBitForm
  rw [← Array.foldl_toList]
  let f := fun (a : Bool) (r : BitRef) => a ^^ W.bit r.word r.bit
  let : RightCommutative f := ⟨fun _ _ _ => Bool.xor_right_comm ..⟩
  exact (eqn.foldl_eq (f := f) false).trans (onReferences tree side sig)

attribute [local irreducible] treeKey checkFixedWord

/-- The lane sweep needs only the pin address. Computing it never hashes
the tree context. The value is used separately in the wiring proof. -/
def controlAddress (j : Fin 12) : Nat :=
  if j.val<8 then 1+32*j.val else 769+32*(j.val-8)

private def controlValue (ctx : String) (j : Fin 12) : BitVec 32 :=
  if h : j.val<8 then (treeKey ctx).get ⟨j.val,h⟩ else
    if j.val=10 then 64 else if j.val=11 then 75 else 0

private theorem sourceControl (ctx : String) (msg : HashBased.Bytes 64) (j : Fin 12) (k : Fin 32) :
    hashInputs ctx msg (controlAddress j+k.val)=(controlValue ctx j).getLsbD k.val := by
  by_cases low : j.val<8
  · simp only [controlAddress,controlValue,ite_eq_left low,dite_eq_left low,hashInputs,
      ite_eq_right (show 1+32*j.val+k.val≠0 by omega),ite_eq_left (show 1+32*j.val+k.val<257 by omega),
      show 1+32*j.val+k.val-1=k.val+32*j.val by omega,Nat.add_mul_div_left _ _ (by decide : 0<32),
      Nat.div_eq_of_lt k.isLt,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.isLt]
    exact congrArg (fun i => ((treeKey ctx).get i).getLsbD k.val) (Fin.ext (Nat.mod_eq_of_lt low))
  · simp only [controlAddress,controlValue,ite_eq_right low,dite_eq_right low,hashInputs,
      ite_eq_right (show 769+32*(j.val-8)+k.val≠0 by omega),
      ite_eq_right (show ¬769+32*(j.val-8)+k.val<257 by omega),
      ite_eq_right (show ¬769+32*(j.val-8)+k.val<769 by omega),
      show 769+32*(j.val-8)+k.val-769=k.val+32*(j.val-8) by omega,
      Nat.add_mul_div_left _ _ (by decide : 0<32),Nat.div_eq_of_lt k.isLt,Nat.zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.isLt]
    have options : j.val=8 ∨ j.val=9 ∨ j.val=10 ∨ j.val=11 := by omega
    rcases options with a|a|a|a <;> rw [a] <;> rfl

/-- The packed witness zeros each physical constant copy for all eight
domain-key words and all four control words in each tree compression. -/
theorem Placed.fixedLane {C p s t W} (tree : Placed C p s t W) (side : Fin 2) (j : Fin 33)
    (ports : ConstantPorts) (checks : checkTreePorts C p.hash (hashInvocation side.val j) (treeContext j) ports)
    (unit : W.bit 0 0=true) (ctl : Fin 12) (k : Fin 32) :
    let lane := ports (p.hash.pinRef (hashInvocation side.val j) (controlAddress ctl+k.val))
    lane.port<C.numPorts ∧ evalBitForm W ((C.ports[lane.port]?.getD default).toPacketRow lane.lane)=false := by
  let v := controlValue (treeContext j) ctl
  let r := p.hash.pinRef (hashInvocation side.val j) (controlAddress ctl+k.val)
  simp only [checkTreePorts,Bool.and_eq_true] at checks
  obtain ⟨⟨⟨⟨keys,lo⟩,hi⟩,len⟩,flags⟩ := checks
  have word : checkFixedWord C p.hash (hashInvocation side.val j) (controlAddress ctl) v ports := by
    by_cases low : ctl.val<8
    · simp only [controlAddress,v,controlValue,ite_eq_left low,dite_eq_left low]
      exact List.all_eq_true.mp keys ⟨ctl.val,low⟩ (List.mem_finRange _)
    · have options : ctl.val=8 ∨ ctl.val=9 ∨ ctl.val=10 ∨ ctl.val=11 := by omega
      rcases options with a|a|a|a
      · have h : ctl=8 := Fin.ext a
        subst ctl; exact lo
      · have h : ctl=9 := Fin.ext a
        subst ctl; exact hi
      · have h : ctl=10 := Fin.ext a
        subst ctl; exact len
      · have h : ctl=11 := Fin.ext a
        subst ctl; exact flags
  unfold checkFixedWord at word
  obtain ⟨active,eqn⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp word k (List.mem_finRange _))
  have bound : controlAddress ctl+k.val<897 := by unfold controlAddress; split <;> omega
  have value : W.bit r.word r.bit=v.getLsbD k.val :=
    ((tree.compressionInputs side j _ bound).symm).trans (sourceControl _ _ ctl k)
  refine ⟨of_decide_eq_true active,?_⟩
  change evalBitForm W ((C.ports[(ports r).port]?.getD default).toPacketRow (ports r).lane)=false
  have form : ((C.ports[(ports r).port]?.getD default).toPacketRow (ports r).lane) =
      (if v.getLsbD k.val then #[⟨0,0⟩,r] else #[r]) := beq_iff_eq.mp eqn
  rw [form]
  cases e : v.getLsbD k.val <;> simp [evalBitForm,unit,value,e]
  simpa using e

end Ironwood.R1CS.Circuit.JoinSplit.Path
