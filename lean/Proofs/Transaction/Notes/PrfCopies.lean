import Proofs.Transaction.Notes.ParentWitness
import Proofs.Transaction.Assembly.FramesTransport

namespace Ironwood.R1CS.Circuit.JoinSplit.NoteParent
open RecoveryJoinSplit TransferPrf RecoveryBlake2 PackedAdder

theorem foldEval {n} (W : Witness n) (rs : Refs) (acc : Bool) :
    rs.foldl (fun a r => a ^^ W.bit r.word r.bit) acc=(acc ^^ eval W rs) := by
  induction rs generalizing acc with
  | nil => simp [eval]
  | cons r rs ih => simp [eval,ih]

/-- Reverse direction of the checked affine copy certificate on a packed
assignment. Source expressions may include several digest pins. -/
theorem copied {C : ChipCircuit} {W : Witness C.numWords} {ix r src}
    (check : bound C ix r src) (bits : W.bit r.word r.bit=eval W src) : Path.ZeroLane W (ix (equation r src)) := by
  obtain ⟨active,eqn⟩ := of_decide_eq_true check
  refine ⟨active,?_⟩
  unfold evalBitForm
  rw [← Array.foldl_toList]
  let f := fun (a : Bool) (r : BitRef) => a ^^ W.bit r.word r.bit
  let : RightCommutative f := ⟨fun _ _ _ => Bool.xor_right_comm ..⟩
  apply (eqn.foldl_eq (f:=f) false).trans
  simp [f,foldEval,equation,bits]

def noteUse (j : Fin 4) (long : Bool) := if long then Use.randomness j else Use.psi j
def digestPin (long : Bool) := if long then 1857 else 1089
def reducedPin (long : Bool) := if long then 2369 else 1601

private theorem Values.digestBit {cm s t j w} (v : Values cm s t j w) (b : Bool) (k : Fin 512) :
    let m := material s t (noteUse j b)
    w (digestPin b+k.val)=(digest m).testBit k.val := by
  cases b with
  | false => exact v 3 k.val k.isLt
  | true => exact v 5 k.val k.isLt

private theorem Values.reducedBit {cm s t j w} (v : Values cm s t j w) (b : Bool) (k : Fin 255) :
    let u := noteUse j b
    w (reducedPin b+k.val)=(reduced (material s t u) u).testBit k.val := by
  cases b with
  | false => exact v 4 k.val k.isLt
  | true => exact v 6 k.val k.isLt

def sites {C} (prf : Groups C) (note : ChipGroup) (_cm : Nat) (j : Fin 4) (long : Bool) : Calls × Reducer :=
  let u := noteUse j long
  let c := ⟨prf.compression,prf.hash.group,u.first,noteRecord note j.val 1601 long⟩
  let r := ⟨note,j.val,digestPin long,(prf.reducer u.isBase).group,u.reducerIndex,reducedPin long⟩
  (c,r)

def Digests {C} (prf : Groups C) (note : ChipGroup) (cm : Nat) (ix : PortIndex) (W : Witness C.numWords) := ∀ j long,
  let (c,r) := sites prf note cm j long
  (∀ k : Fin 512, Path.ZeroLane W (ix (equation (note.pinRef j.val (r.retPin+k.val))
    (returned c.chip c.group (c.first+c.lastIndex) k))) ∧
    Path.ZeroLane W (ix (equation (r.group.pinRef r.invocation (1+k.val)) (wire note j.val (r.retPin+k.val))))) ∧
  ∀ k : Fin 255, Path.ZeroLane W (ix (equation (note.pinRef j.val (r.resultPin+k.val))
    (wire r.group r.invocation (771+k.val))))

/-- All 10,232 actual copy lanes for the eight note digest and reduced-value
returns, including the intermediate relay through the note frame. -/
theorem digests {C prf s t W} (family : @TransferPrf.Placed C prf s t W) (pc : RecoveryBlake2.check prf.compression)
    {note cm} (parents : ∀ j : Fin 4, Values cm s t j (note.pinVal W j.val)) (ix : PortIndex)
    (checks : ∀ j long, let (c,r) := sites prf note cm j long; r.check c C ix=true ∧ Reduction.resultCheck r C ix=true) :
    Digests prf note cm ix W := by
  intro j b
  let u := noteUse j b
  let c := (sites prf note cm j b).1
  let r := (sites prf note cm j b).2
  have duration : c.lastIndex=u.two.toNat := by cases b <;> rfl
  let phys := family u
  have done := checks j b
  change r.check c C ix=true ∧ Reduction.resultCheck r C ix=true at done
  constructor
  · intro k
    obtain ⟨toCaller,toReducer⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp done.1 k (List.mem_finRange _))
    have p := (parents j).digestBit b k
    have terminal := phys.digestBit pc k
    constructor
    · apply copied toCaller
      rw [evalReturned,duration]
      exact p.trans terminal.symm
    · apply copied toReducer
      simp only [wire,eval,Bool.xor_false]
      exact (phys.digest k).trans (terminal.trans p.symm)
  · intro k
    apply copied (List.all_eq_true.mp done.2 k (List.mem_finRange _))
    simp only [wire,eval,Bool.xor_false]
    exact ((parents j).reducedBit b k).trans (phys.remainderBit k).symm

end Ironwood.R1CS.Circuit.JoinSplit.NoteParent
