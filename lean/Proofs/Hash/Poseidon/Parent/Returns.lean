import Proofs.Hash.Poseidon.Parent.Placement

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open Matrix PackedAdder RecoveryBlake2 CompiledWitness TransferPrf PermutationParent PointFrame
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

theorem PermutationBatch.Installed.fields {C s} {r : RoundBatch C s} {b : PermutationBatch r} {xy W}
    (h : b.Installed xy W) (side : Fin 2) :
    Words r.offsets s (xy side).1 (xy side).2 (b.member.group.pinVal W side.val) := by
  obtain ⟨z,frame,keep⟩ := h.registers side
  apply frame.words.transport b.layout.space
  simpa only [b.body] using keep

theorem RoundBatch.Installed.outBit {C s} {r : RoundBatch C s} {xy W} (rounds : r.Installed xy W)
    (j : RoundIndex) (field : Fin 3) (bit : Fin 255) :
    eval W ((r.frame j).site.out (255*field.val+bit.val))=
      (afterRound s (xy j.1).1 (xy j.1).2 j.2 field).val.testBit bit.val := by
  let a := (r.frame j).site
  obtain ⟨z,localOk,keep⟩ := rounds.registers j
  have bounds := (r.frame j).bounds
  simp only [roundBounds,Bool.and_eq_true] at bounds
  have output := localOk.1.outputs field
  have same := translateOutput (d:={a.definition with body:=a.group.body}) bounds.2 keep field
  have bitEq := congrArg (fun n : Nat => n.testBit bit.val) ((congrArg BitVec.toNat same).trans output)
  rw [BitVec.testBit_toNat,show outputWord {a.definition with body:=a.group.body} _ field=_ from rfl] at bitEq
  change (outputWord a.definition (a.group.pinVal W a.instanceIndex) field).getLsbD bit.val=_ at bitEq
  simp only [outputWord,decode_bit _ _ bit.isLt] at bitEq
  simp only [RoundSite.out,PositionalPorts.evalForm,afterRound,prefixNext]
  simpa only [Nat.mul_comm 255,Round.eval,sboxResult,roundInput,a] using bitEq

def PermutationBatch.returnRef {C s} {r : RoundBatch C s} (b : PermutationBatch r) (j : RoundIndex) (k : Nat) :=
  b.member.group.pinRef j.1.val (r.offsets j.2+k)

def PermutationBatch.returnChecks {C s} {r : RoundBatch C s} (b : PermutationBatch r) (ix : PortIndex) :=
  roundOrder.all fun j => (List.range 765).all fun k =>
    bound C ix (b.returnRef j k) ((r.frame j).site.out k)

def PermutationBatch.ReturnCopies {C s} {r : RoundBatch C s} (b : PermutationBatch r) (ix : PortIndex) (W : Witness C.numWords) :=
  ∀ (j : RoundIndex) (k : Fin 765), Path.ZeroLane W (ix (equation (b.returnRef j k.val) ((r.frame j).site.out k.val)))

/-- The 97,920 actual caller return copies agree on the installed parents and
rounds, including every intermediate state on both sides of a basis change. -/
theorem PermutationBatch.Installed.returns {C s} {r : RoundBatch C s} {b : PermutationBatch r} {xy W}
    (h : b.Installed xy W) (rounds : r.Installed xy W) {ix} (ok : b.returnChecks ix) : b.ReturnCopies ix W := by
  intro j k
  let f : Fin 3 := ⟨k.val/255,by have := k.isLt;omega⟩
  let bit : Fin 255 := ⟨k.val%255,Nat.mod_lt _ (by decide)⟩
  have split : 255*f.val+bit.val=k.val := Nat.div_add_mod _ _
  apply NoteParent.copied (List.all_eq_true.mp (List.all_eq_true.mp ok j (roundCoverage _)) _ (List.mem_range.mpr k.isLt))
  change b.member.group.pinVal W j.1.val (r.offsets j.2+k.val)=_
  have parent := readBit ((h.fields j.1).states j.2 f) bit.isLt
  have child := rounds.outBit j f bit
  rw [split] at child
  simpa only [Nat.add_assoc,split] using parent.trans child.symm

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
