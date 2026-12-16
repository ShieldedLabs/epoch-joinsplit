import Proofs.Transaction.Assembly.Keys

namespace Ironwood.R1CS.Circuit.JoinSplit.RootWitness
open HashBased RecoveryJoinSplit PackedAdder

def region (i : Fin 6) : BusWriter.Region :=
  match i.val with
  | 0 => ⟨1,1600⟩
  | 1 => ⟨1601,1020⟩
  | 2 => ⟨Connection.inputReturn 0,829⟩
  | 3 => ⟨Connection.outputReturn 0,319⟩
  | 4 => ⟨Connection.inputReturn 1,829⟩
  | _ => ⟨Connection.outputReturn 1,319⟩

def opened (t : Transfer) (j : Fin 2) := openInput Orchard.parameters (keys Orchard.parameters t.spendingKey) (t.inputs j).toInputNote

def inputBits (t : Transfer) (j : Fin 2) (k : Nat) :=
  if k<255 then (opened t j).cmx.val.testBit k else if k<510 then (t.inputs j).rho.val.testBit (k-255)
  else if k<574 then (t.inputs j).value.getLsbD (k-510) else (opened t j).nf.val.testBit (k-574)

def outputBits (t : Transfer) (j : Fin 2) (k : Nat) :=
  if k<255 then (outputCommitment Orchard.parameters (t.outputs j) (opened t j).nf).val.testBit k
  else (t.outputs j).value.getLsbD (k-255)

def data (s : Statement) (t : Transfer) (i : Fin 6) (k : Nat) : Bool :=
  match i.val with
  | 0 => Path.byteBitAt s.encode k
  | 1 => (KeyParent.keyWord (keys Orchard.parameters t.spendingKey) (Fin.ofNat 4 (k/255))).val.testBit (k%255)
  | 2 => inputBits t 0 k
  | 3 => outputBits t 0 k
  | 4 => inputBits t 1 k
  | _ => outputBits t 1 k

def Values (s : Statement) (t : Transfer) (w : Nat → Bool) :=
  ∀ (i : Fin 6) k, k<(region i).width → w ((region i).start+k)=data s t i k

theorem Values.publicBit {s t w} (v : Values s t w) (k : Nat) (hk : k<1600) :
    w (1+k)=Path.byteBitAt s.encode k := v 0 k hk

theorem Values.input {s t w} (v : Values s t w) (j : Fin 2) (k : Nat) (hk : k<829) :
    w (Connection.inputReturn j+k)=inputBits t j k := by
  fin_cases j
  · exact v 2 k hk
  · exact v 4 k hk

theorem Values.output {s t w} (v : Values s t w) (j : Fin 2) (k : Nat) (hk : k<319) :
    w (Connection.outputReturn j+k)=outputBits t j k := by
  fin_cases j
  · exact v 3 k hk
  · exact v 5 k hk

def publishedField (s : Statement) (f : Published) (j : Fin 2) :=
  match f with | .nullifier => s.nullifier j | .commitment => s.commitmentX j

private theorem encodedField (s : Statement) (f : Published) (j : Fin 2) (k : Fin 256) :
    Path.byteBitAt s.encode (f.start j+k.val)=(publishedField s f j).val.testBit k.val := by
  have bits (x : Base) := NoteInput.le_bit 32 k.val (x.isLt.trans (by decide : baseModulus<2^(8*32)))
  have bound := k.isLt
  cases f <;> fin_cases j
  all_goals
    simp only [Statement.encode,Published.start,publishedField,NoteInput.bytes_append]
    simp (disch := omega) [bits]
    split_ifs <;> first | omega | rfl

attribute [local irreducible] opened openInput outputCommitment Statement.encode

private theorem Values.publish {s t w} (v : Values s t w) (h : transferRules Orchard.parameters s t)
    (f : Published) (j : Fin 2) (k : Fin 256) : w (1+f.start j+k.val) =
      if k.val<255 then w (f.resultPin j+k.val) else false := by
  rw [Nat.add_assoc,v.publicBit _ (by cases f <;> simp [Published.start] <;> omega),encodedField]
  by_cases low : k.val<255
  · rw [ite_eq_left low]
    cases f with
    | nullifier =>
      change (s.nullifier j).val.testBit k.val=w (Connection.inputReturn j+574+k.val)
      rw [Nat.add_assoc,v.input _ _ (by omega)]
      have eqn : s.nullifier j=(opened t j).nf := by unfold opened;exact (h.2.2 j).2.2.2.1
      simp only [inputBits,ite_eq_right (by omega : ¬574+k.val<255),ite_eq_right (by omega : ¬574+k.val<510),
        ite_eq_right (by omega : ¬574+k.val<574),Nat.add_sub_cancel_left,eqn]
    | commitment =>
      change (s.commitmentX j).val.testBit k.val=w (Connection.outputReturn j+k.val)
      rw [v.output _ _ (by omega)]
      have eqn : s.commitmentX j=outputCommitment Orchard.parameters (t.outputs j) (opened t j).nf := by unfold opened;exact (h.2.2 j).2.2.2.2.2
      simp [outputBits,low,eqn]
  · rw [ite_eq_right low,show k.val=255 by omega,Nat.testBit_lt_two_pow ((publishedField s f j).isLt.trans (by decide))]

/-- Every scalar gate in the root frame is a publication equality. The four
255-bit fields include one checked zero padding bit each. -/
def check (g : ChipGroup) := decide (64*g.body.packets=1024) &&
  (List.finRange 1024).all fun e =>
    let j := Fin.ofNat 2 (e.val/512)
    let f := if e.val%512<256 then Published.nullifier else .commitment
    let k := e.val%256
    equalityGate g.body e.val (1+f.start j+k) (if k<255 then some (f.resultPin j+k) else none)

private theorem equalityHolds {b : ChipBody} {e p other} (checked : equalityGate b e p other)
    (w : Nat → Bool) (equal : w p=(other.map w).getD false) : HoldsAt b w e := by
  obtain ⟨_,a,bs,c⟩ := of_decide_eq_true checked
  change ((b.localA.pins e).foldl _ false && (b.localB.pins e).foldl _ false)=(b.localC.pins e).foldl _ false
  cases other with
  | none =>
    rw [a,bs,c]
    simp [show w p=false from equal]
  | some q =>
    rw [a,bs,c]
    simp [show w p=w q from equal]

theorem complete {g : ChipGroup} (ck : check g) (bounds : BusWriter.valid region (64*g.body.usedWords))
    {s t} (h : transferRules Orchard.parameters s t) (old : Nat → Bool) (unit : old 0=true) :
    ∃ z, z 0=true ∧ g.body.LocalHolds z ∧ Values s t z := by
  let z := BusWriter.write region (data s t) old
  have vals : Values s t z := fun i k hk => BusWriter.atBit bounds _ _ i k hk
  refine ⟨z,(BusWriter.unit bounds ..).trans unit,fun e => ?_,vals⟩
  obtain ⟨size,all⟩ := Bool.and_eq_true_iff.mp ck
  have limit : 64*g.body.packets=1024 := of_decide_eq_true size
  have gate := List.all_eq_true.mp all ⟨e.val,limit ▸ e.isLt⟩ (List.mem_finRange _)
  let j := Fin.ofNat 2 (e.val/512)
  let f := if e.val%512<256 then Published.nullifier else .commitment
  let k : Fin 256 := ⟨e.val%256,Nat.mod_lt _ (by decide)⟩
  apply equalityHolds gate z
  have eqn := vals.publish h f j k
  by_cases low : k.val<255
  · exact (by simpa only [ite_eq_left low,Option.map_some,Option.getD_some] using eqn :
      z (1+f.start j+k.val)=((if k.val<255 then some (f.resultPin j+k.val) else none).map z).getD false)
  · exact (by simpa only [ite_eq_right low,Option.map_none,Option.getD_none] using eqn :
      z (1+f.start j+k.val)=((if k.val<255 then some (f.resultPin j+k.val) else none).map z).getD false)

end Ironwood.R1CS.Circuit.JoinSplit.RootWitness
