import Proofs.Hash.Poseidon.Round.Copies

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open RecoveryJoinSplit RecoveryBlake2 PermutationParent TransferInputs PointFrame
local instance : NeZero baseModulus := ⟨by decide⟩
attribute [local irreducible] Orchard.parameters keys poseidon

def nullifierBoundary {C s} {r : RoundBatch C s} (b : PermutationBatch r) (g : RootGroups) (j : Fin 2) :
    Boundary := ⟨g.input,b.member.group,j.val,4161,r.offsets (Fin.last 63),6203⟩

def boundaryChecks {C s} {r : RoundBatch C s} (b : PermutationBatch r) (g : RootGroups) (ix : PortIndex) :=
  (List.finRange 2).all fun j => (nullifierBoundary b g j).check C ix

def NullifierCopies {C s} {r : RoundBatch C s} (b : PermutationBatch r) (g : RootGroups) (ix : PortIndex) (W : Witness C.numWords) :=
  ∀ (j : Fin 2) (i : Fin 3) (k : Fin 255),
    let (a,z) := (nullifierBoundary b g j).wordPair i
    Path.ZeroLane W (ix (equation (z.ref k.val) [a.ref k.val]))

private theorem nkBit {p t j w} (inputs : InputValues p t j w) (k : Fin 255) :
    w (1+k.val)=(keys Orchard.parameters t.spendingKey).nk.val.testBit k.val := by
  have bit := inputs 0 k.val (by change k.val<765;have := k.isLt;omega)
  change w (1+k.val)=(KeyParent.keyWord _ (Fin.ofNat 4 (1+k.val/255))).val.testBit (k.val%255) at bit
  simpa only [Nat.div_eq_of_lt k.isLt,Nat.add_zero,Nat.mod_eq_of_lt k.isLt,KeyParent.keyWord,show (Fin.ofNat 4 1).val=1 from rfl] using bit

private theorem finalBits {s atPin x y w} (fields : Words atPin s x y w) (model : s.check Orchard.parameters) (k : Fin 255) :
    w (atPin (Fin.last 63)+k.val)=(poseidon Orchard.parameters x y).val.testBit k.val := by
  have ret := readBit (fields.states (Fin.last 63) 0) k.isLt
  have fin : afterRound s x y (Fin.last 63) 0=poseidon Orchard.parameters x y := prefixResult model _ _
  have compat (f : F) : ZMod.val f=(show Base from f).val := rfl
  have same := (congrArg (fun f : F => ZMod.val f) fin).trans (compat _)
  simpa only [Fin.val_zero,Nat.mul_zero,Nat.add_zero] using ret.trans (congrArg (fun n : Nat => n.testBit k.val) same)

private theorem edgeBits {n} (W : Witness n) (a b : ChipGroup) (side last : Nat) (k : Fin 255)
    (nk : b.pinVal W side (1+k.val)=a.pinVal W side (1+k.val))
    (rho : b.pinVal W side (256+k.val)=a.pinVal W side (4161+k.val))
    (result : a.pinVal W side (6203+k.val)=b.pinVal W side (last+k.val)) (i : Fin 3) :
    let edge : Boundary := ⟨a,b,side,4161,last,6203⟩
    let (src,dst) := edge.wordPair i
    W.bit (dst.ref k.val).word (dst.ref k.val).bit=eval W [src.ref k.val] := by
  fin_cases i <;> first | simpa [Boundary.wordPair,FieldAdd.Coordinate.ref,eval,ChipGroup.pinVal] using nk
                        | simpa [Boundary.wordPair,FieldAdd.Coordinate.ref,eval,ChipGroup.pinVal] using rho
                        | simpa [Boundary.wordPair,FieldAdd.Coordinate.ref,eval,ChipGroup.pinVal] using result

private theorem fieldEqual {u v : Nat → Bool} {n m : Nat} {x : F} (a : Reads u n x) (b : Reads v m x) (k : Fin 255) :
    u (n+k.val)=v (m+k.val) := (readBit a k.isLt).trans (readBit b k.isLt).symm

private theorem nkRead {p t j w} (inputs : InputValues p t j w) : Reads w 1 (nullifierInputs t j).1 :=
  PositionalPorts.readsOfBits (fun k h => nkBit inputs ⟨k,h⟩)

private theorem edgeProof {C : ChipCircuit} (W : Witness C.numWords) (a b : ChipGroup) (side last : Nat)
    (ix : PortIndex) (edge : Boundary := ⟨a,b,side,4161,last,6203⟩)
    (equal : edge=⟨a,b,side,4161,last,6203⟩ := by rfl) (ok : edge.check C ix)
    (nk : ∀ k : Fin 255, b.pinVal W side (1+k.val)=a.pinVal W side (1+k.val))
    (rho : ∀ k : Fin 255, b.pinVal W side (256+k.val)=a.pinVal W side (4161+k.val))
    (result : ∀ k : Fin 255, a.pinVal W side (6203+k.val)=b.pinVal W side (last+k.val)) (i : Fin 3) (k : Fin 255) :
    let (src,dst) := edge.wordPair i
    Path.ZeroLane W (ix (equation (dst.ref k.val) [src.ref k.val])) := by
  subst edge
  apply NoteParent.copied (List.all_eq_true.mp (List.all_eq_true.mp ok i (List.mem_finRange _)) k (List.mem_finRange _))
  exact edgeBits W a b side last k (nk k) (rho k) (result k) i

private theorem rhoInput {p t j w} (inputs : InputValues p t j w) : Reads w 4161 (nullifierInputs t j).2 :=
  rhoRead inputs

private theorem permutationValue (t : Transfer) (j : Fin 2) :
    permutation t j=poseidon Orchard.parameters (nullifierInputs t j).1 (nullifierInputs t j).2 := by
  unfold permutation nullifierInputs
  rfl

private theorem baseRead {w n} (v : Base) (h : Reads w n v) (k : Fin 255) :
    w (n+k.val)=v.val.testBit k.val := readBit h k.isLt

private theorem returnInput {s atPin t j a b} (ready : InputProducts t j a)
    (fields : Words atPin s (nullifierInputs t j).1 (nullifierInputs t j).2 b)
    (model : s.check Orchard.parameters) (k : Fin 255) : a (6203+k.val)=b (atPin (Fin.last 63)+k.val) :=
  (baseRead (permutation t j) ready.poseidon k).trans <|
    (congrArg (fun v : Base => v.val.testBit k.val) (permutationValue t j)).trans (finalBits fields model k).symm

theorem PermutationBatch.Installed.boundary {C s} {r : RoundBatch C s} {b : PermutationBatch r} {g st t W}
    (parents : b.Installed (nullifierInputs t) W) (placed : TransferInputs.Placed g st t W) (apps : Parents g t W)
    (model : s.check Orchard.parameters) {ix} (ok : boundaryChecks b g ix) : NullifierCopies b g ix W := by
  intro j
  have fields := parents.fields j
  apply edgeProof W g.input b.member.group j.val (r.offsets (Fin.last 63)) ix (nullifierBoundary b g j) rfl
    (List.all_eq_true.mp ok j (List.mem_finRange _)) (fieldEqual fields.first (nkRead (placed.inputs j)))
    (fieldEqual fields.second (rhoInput (placed.inputs j))) (returnInput (apps.inputs j).2 fields model)


end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
