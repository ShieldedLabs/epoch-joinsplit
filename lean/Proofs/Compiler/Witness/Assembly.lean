import Proofs.Compiler.Gates
import Proofs.Compiler.Witness.Words

namespace Ironwood.R1CS.CompiledWitness

private theorem xorFold {α : Type} {xs : List α} {f g : α → Bool} (h : ∀ x∈xs, f x=g x) (acc : Bool) :
    xs.foldl (fun a x => a ^^ f x) acc=xs.foldl (fun a x => a ^^ g x) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons,h x (by simp)]
    exact ih (fun z mz => h z (List.mem_cons_of_mem _ mz)) _

theorem localEq {b : ChipBody} (bounds : b.checkPinBounds) {w v : Nat → Bool}
    (same : ∀ p≤64*b.usedWords, w p=v p) (side : Side) (e : Nat) : b.evalLocal side w e=b.evalLocal side v e := by
  simp only [ChipBody.evalLocal,←Array.foldl_toList]
  apply xorFold
  intro x member
  have inPins : x∈(b.csr side).pins e := Array.mem_toList_iff.mp member
  obtain ⟨i,hi,found⟩ := Array.mem_extract_iff_getElem.mp inPins
  apply same
  rw [←found]
  have listed : side∈[Side.a,.b,.c] := by cases side <;> simp
  exact of_decide_eq_true (Array.all_eq_true.mp (List.all_eq_true.mp bounds side listed) _ (by omega))

/-- Evaluate the copy constraints using just the public input and local frame
pins resolved through the compiler's word ranges. -/
def Compatible (C : ChipCircuit) (pub : Witness C.publicWords) (v : Values) : Prop :=
  ∀ p∈C.ports, ∀ k : Fin 64, (p.toPacketRow k).foldl (fun acc r => acc ^^ read C pub v r) false=false

/-- Pack the public data and local witness values. Disjoint word placement
preserves each frame pin, its affine unit and its complete local gate system.
Packet and copy padding are both satisfied. -/
theorem satisfies (C : ChipCircuit) (pub : Witness C.publicWords) (v : Values)
    (words : checkWords C.numWords C.publicWords C.groups.toList)
    (packets : checkFramePlacement C.numPackets 0 C.groups.toList)
    (bounds : ∀ g∈C.groups.toList, g.body.checkPinBounds=true)
    (positive : 0<C.publicWords) (unit : pub.bit 0 0=true)
    (frames : ∀ g∈C.groups.toList, ∀ i<g.invocations, v g i 0=true ∧ g.body.LocalHolds (v g i))
    (copies : Compatible C pub v) : C.Satisfies pub (assemble C pub v) := by
  let W := assemble C pub v
  refine ⟨publicHolds pub v positive (cursorBound words) unit,
    C.gates_of_checkedFrames W packets ?_,?_⟩
  · intro g mem i active e
    obtain ⟨one,valid⟩ := frames g mem i active
    have ext (p : Nat) (b : p≤64*g.body.usedWords) : g.pinVal W i p=v g i p := pin words unit positive mem active b one
    rw [localEq (bounds g mem) ext .a,localEq (bounds g mem) ext .b,localEq (bounds g mem) ext .c]
    exact valid e
  · intro p
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let k : Fin 64 := ⟨j,hj⟩
    change (evalPacketRow W (C.toInstance.copy p)).getLsbD k.val=(0#64).getLsbD k.val
    rw [evalPacketRow_getLsbD,BitVec.getLsbD_zero]
    change evalBitForm W ((C.ports[p.val]?.getD ⟨#[],#[],0#64⟩).toPacketRow k)=false
    cases item : C.ports[p.val]? with
    | none => simp [Port.toPacketRow]
    | some port =>
      change (port.toPacketRow k).foldl (fun acc r => acc ^^ W.bit r.word r.bit) false=false
      simp only [←Array.foldl_toList] at *
      exact (xorFold (xs := (port.toPacketRow k).toList) (fun _ _ => bit _) false).trans <|
        by simpa only [Array.foldl_toList] using copies port (Array.mem_of_getElem? item) k

end Ironwood.R1CS.CompiledWitness
