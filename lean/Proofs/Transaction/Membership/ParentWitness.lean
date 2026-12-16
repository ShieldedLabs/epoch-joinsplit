import Proofs.Transaction.Membership.Assignments
import Proofs.Curve.Addition.Chord.Witness

namespace Ironwood.R1CS.Circuit.JoinSplit.Path
open PointSelectors PackedAdder Reduction HashBased RecoveryJoinSplit

private def zeroInputs := (List.range 64).map fun k => [0,511+k]

private def swaps (b : ChipBody) := (List.range 32).all fun j => (List.range 256).all fun k =>
  gateAt b (256*j+k) [direction j] [node j+k,sibling j+k] [node j+k,left j+k]

private def finalChecks (b : ChipBody) := (List.range 256).all fun k =>
  gateAt b (8255+k) [0,25791] [575+k,node 32+k] []

structure ParentWriter (b : ChipBody) where
  tree : ProductTree
  zero : tree.checkLeaves b zeroInputs
  gates : tree.gatesBefore 8255
  output : tree.output=[25791]
  buildTree : Forward.check b 8192 25729 63
  select : swaps b
  compare : finalChecks b
  padding : (List.range (64*b.packets-8511)).all fun j => gateAt b (8511+j) [] [] []

def parentWriter? (b : ChipBody) : Option (ParentWriter b) := do
  let t ← ProductTree.locate b 8192 zeroInputs
  if h : t.checkLeaves b zeroInputs ∧ t.gatesBefore 8255 ∧ t.output=[25791] ∧ Forward.check b 8192 25729 63 ∧
      swaps b ∧ finalChecks b ∧ ((List.range (64*b.packets-8511)).all fun j => gateAt b (8511+j) [] [] []) then
    return ⟨t,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
  else none

private theorem swapGates {b : ChipBody} (cert : swaps b) {z cmx i anchor} (data : PathValues z cmx i anchor) :
    PrefixHolds b z 8192 := by
  intro e he
  let j : Fin 32 := ⟨e/256,by omega⟩
  let k : Fin 256 := ⟨e%256,by omega⟩
  have ok := List.all_eq_true.mp (List.all_eq_true.mp cert j.val (List.mem_range.mpr j.isLt)) k.val (List.mem_range.mpr k.isLt)
  rw [show 256*j.val+k.val=e by dsimp [j,k];omega] at ok
  apply (gateAt_iff ok z).mpr
  simp only [parity,Bool.xor_false,data.dir j,data.adjacent j k,data.selected j k]
  have cur : z (node j.val+k.val)=byteBitAt (nodesFor cmx i j.val) k.val := data.current j.castSucc k
  rw [cur]
  cases i.position.getLsbD j.val <;> simp

/-- Complete packed path-parent witness under precisely the membership clause
of the independent opening, including the zero-amount exemption. -/
theorem parentComplete {b : ChipBody} (cert : ParentWriter b) (cmx : Base) (i : Input) (anchor : Digest)
    (membership : i.value=0 ∨ membershipRoot cmx i.rho i.position i.siblings=anchor) :
    ∃ z, b.LocalHolds z ∧ PathValues z cmx i anchor := by
  let w := pathInputs cmx i anchor
  obtain ⟨z,keep,tree⟩ := Forward.complete cert.buildTree w
  have data : PathValues z cmx i anchor := pathValues keep
  have select := swapGates cert.select data
  have prefixOK : PrefixHolds b z 8255 := by
    intro e he
    by_cases low : e<8192
    · exact select e low
    · exact (show 8192+(e-8192)=e by omega) ▸ tree z (fun _ _ => rfl) _ (by omega)
  have root := ProductTree.matchesPrefix prefixOK cert.gates cert.zero
  rw [cert.output] at root
  simp only [parity,Bool.xor_false] at root
  refine ⟨z,fun e => ?_,data⟩
  by_cases active : e.val<8255
  · exact prefixOK e.val active
  by_cases guard : e.val<8511
  · let k : Fin 256 := ⟨e.val-8255,by omega⟩
    have ok := List.all_eq_true.mp cert.compare k.val (List.mem_range.mpr k.isLt)
    rw [show 8255+k.val=e.val by dsimp [k];omega] at ok
    apply (gateAt_iff ok z).mpr
    simp only [parity,Bool.xor_false,data.unit,data.root k]
    rcases membership with empty|member
    · have all : zeroInputs.all (parity z)=true := by
        apply List.all_eq_true.mpr
        intro x hx
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
        simp only [parity,Bool.xor_false,data.unit,data.amount ⟨j,List.mem_range.mp hj⟩,empty]
        change (true ^^ (0#64).getLsbD j)=true
        rw [BitVec.getLsbD_zero,Bool.xor_false]
      rw [root,all];rfl
    · have last := (data.current 32 k).trans (congrArg (byteBitAt · k.val) ((lastNode cmx i).trans member))
      change z (node 32+k.val)=byteBitAt anchor k.val at last
      simp [last]
  · have ok := List.all_eq_true.mp cert.padding (e.val-8511) (List.mem_range.mpr (by have := e.isLt;omega))
    rw [show 8511+(e.val-8511)=e.val by omega] at ok
    exact (gateAt_iff ok z).mpr rfl

end Ironwood.R1CS.Circuit.JoinSplit.Path
