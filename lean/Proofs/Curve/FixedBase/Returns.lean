import Proofs.Curve.FixedBase.Placement

/-! The multiplication witness and the caller are built independently.
The same transfer supplies the scalar and all 510 expected result bits. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.FixedLookup
open PackedAdder PoseidonProof RecoveryBlake2 PositionalPorts ParameterCheck
open TransferInputs TransferInputs.TransferAddition TransferPrf
open RecoveryJoinSplit (Statement Transfer Point)
attribute [local irreducible] RecoveryJoinSplit.Orchard.parameters RecoveryJoinSplit.expandSeed
  RecoveryJoinSplit.Point.scale RecoveryJoinSplit.keys noteOperands material
set_option maxRecDepth 8192

structure Caller where
  group : ChipGroup
  index : Nat
  base : Fin 4
  operand : Nat
  result : Nat

namespace Caller

def spend (g : RootGroups) : Caller := ⟨g.keys,0,0,769,1024⟩

def view (g : RootGroups) (internal : Bool) : Caller :=
  if internal then ⟨g.keys,0,1,4097,g.pins.internalIvk-510⟩
  else ⟨g.keys,0,1,3329,g.pins.externalIvk-510⟩

def note (group : ChipGroup) (cm : Nat) (j : Fin 4) : Caller := ⟨group,j.val,2,2369,cm-765⟩
def nullifier (g : RootGroups) (j : Fin 2) : Caller := ⟨g.input,j.val,3,6971,g.pins.nf-765⟩

/-- The batch is collected in base order. Check each association against
the physical addresses, including the order of the four note calls. -/
def site (g : RootGroups) (notes : ChipGroup) (cm : Nat) : Fin 9 → Caller
  | ⟨0,_⟩ => spend g
  | ⟨1,_⟩ => view g false
  | ⟨2,_⟩ => view g true
  | ⟨i+3,_⟩ => if h : i<4 then note notes cm ⟨i,h⟩ else nullifier g ⟨i-4,by omega⟩

variable (a : Caller) {C : ChipCircuit} {params width ix} (u : ScalarUse C params width ix)

def Correct {n} (W : Witness n) :=
  let w := a.group.pinVal W a.index
  PointAt w a.result (((bases RecoveryJoinSplit.Orchard.parameters).get a.base).scale
    (RecoveryJoinSplit.scalar (natAt w a.operand)))

def Checked :=
  a.base=u.base ∧ a.operand=u.operand ∧
  NoteInput.startWord a.group a.index = NoteInput.startWord u.parent.group u.caller ∧
  ∀ k : Fin 510, bound C ix (a.group.pinRef a.index (a.result+k.val))
    (wire u.frame.member.group u.inv (sumPin width (count width-1)+k.val)) = true

instance : Decidable (a.Checked u) := by unfold Checked; infer_instance

def Returns (W : Witness C.numWords) :=
  ∀ k : Fin 510, Path.ZeroLane W (ix (equation (a.group.pinRef a.index (a.result+k.val))
    (wire u.frame.member.group u.inv (sumPin width (count width-1)+k.val))))

theorem place {W} (checked : a.Checked u) (placed : u.Placed W) (ok : a.Correct W) :
    a.Returns u W := by
  obtain ⟨base,operand,same,wires⟩ := checked
  obtain ⟨raw,frame,read⟩ := placed.values
  have arg : scalar (u.seed W) = natAt (a.group.pinVal W a.index) a.operand := by
    rw [NoteInput.samePins same W,operand]
    apply congrArg BitVec.toNat
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [Canonical.value,decode_bit _ _ hi,consecutive,parity,ScalarUse.seed,show 1+i≤255 by omega]
  intro k
  apply NoteParent.copied (wires k)
  have bit := frame.result k
  rw [u.writer.returns,Array.getElem?_ofFn,dite_eq_left k.isLt,arg,←base] at bit
  change (raw (sumPin width (count width-1)+k.val) ^^ false) = _ at bit
  rw [Bool.xor_false] at bit
  have value := read (sumPin width (count width-1)+k.val) (by have := u.portSpace; omega)
  simpa only [wire,eval,Bool.xor_false,ChipGroup.pinVal] using (ok k).trans (value.trans bit).symm

open RecoveryJoinSplit (scalarModulus)
open RecoveryJoinSplit.Orchard (parameters)

private theorem ofBits {w : Nat → Bool} {pin : Nat} {p : Point}
    (bits : ∀ k : Fin 510, w (pin+k.val) = pointBit p k.val) : PointAt w pin p := by
  intro k
  simpa only [pointBit,Fin.ofNat_val_eq_self] using bits k

/-- The PRF reducer writes the scalar residue. The statement reduces the
unrestricted digest when it forms the curve point. -/
private theorem reducedPoint {w : Nat → Bool} {pin out : Nat} (p : Point) (n : Nat)
    (arg : ∀ k : Fin 255, w (pin+k.val) = (n % scalarModulus).testBit k.val)
    (result : ∀ k : Fin 510, w (out+k.val) =
      pointBit (p.scale (RecoveryJoinSplit.scalar n)) k.val) :
    PointAt w out (p.scale (RecoveryJoinSplit.scalar (natAt w pin))) := by
  rw [NoteParent.natWord ((Nat.mod_lt n (by decide : 0<scalarModulus)).trans (by decide)) arg]
  have same : RecoveryJoinSplit.scalar (n%scalarModulus) = RecoveryJoinSplit.scalar n :=
    Fin.ext (Nat.mod_mod _ _)
  rw [same]
  exact ofBits result

variable {g : RootGroups} {s : Statement} {t : Transfer} {notes : ChipGroup} {cm : Nat}
  {W : Witness C.numWords}

private theorem valueOfRead {w pin} {x : RecoveryJoinSplit.Base} (h : PointFrame.Reads w pin x) :
    natAt w pin = x.val := h

theorem correct (key : KeyParent.Values ⟨g.pins.externalIvk,g.pins.internalIvk⟩ s t (g.keys.pinVal W 0))
    (args : ∀ j : Fin 4, NoteParent.Values cm s t j (notes.pinVal W j.val))
    (inputs : TransferInputs.Placed g s t W) (parents : Parents g t W) (i : Fin 9) :
    (site g notes cm i).Correct W := by
  match i with
  | ⟨0,_⟩ =>
    apply reducedPoint (w := g.keys.pinVal W 0) (pin := 769) (out := 1024)
      parameters.spendGenerator (RecoveryJoinSplit.expandSeed t.spendingKey 6)
    · intro k
      have h := key 2 k.val k.isLt
      unfold KeyParent.data at h
      unfold material at h
      exact h
    · intro k
      have h := key 3 k.val k.isLt
      unfold KeyParent.data at h
      unfold RecoveryJoinSplit.keys at h
      exact h
  | ⟨1,_⟩ =>
    exact reducedPoint (w := g.keys.pinVal W 0) (pin := 3329) (out := g.pins.externalIvk-510)
      parameters.ivkBlinder (NoteParent.digest (material s t (.key 2)))
      (fun k => key 7 k.val k.isLt) (fun k => key 12 k.val k.isLt)
  | ⟨2,_⟩ =>
    exact reducedPoint (w := g.keys.pinVal W 0) (pin := 4097) (out := g.pins.internalIvk-510)
      parameters.ivkBlinder (NoteParent.digest (material s t (.key 3)))
      (fun k => key 9 k.val k.isLt) (fun k => key 13 k.val k.isLt)
  | ⟨n+3,h⟩ =>
    rw [site]
    split
    next small =>
      let j : Fin 4 := ⟨n,small⟩
      exact reducedPoint (w := notes.pinVal W j.val) (pin := 2369) (out := cm-765)
        parameters.noteBlinder (NoteParent.digest (material s t (.randomness j)))
        (fun k => args j 6 k.val k.isLt) (fun k => args j 8 k.val k.isLt)
    next large =>
      let j : Fin 2 := ⟨n-4,by omega⟩
      have sum : natAt (g.input.pinVal W j.val) 6971 = (permutation t j+psi t j).val :=
        valueOfRead (parents.inputs j).2.scalar
      change PointAt (g.input.pinVal W j.val) (g.pins.nf-765)
        (parameters.nullifierGenerator.scale (RecoveryJoinSplit.scalar (natAt (g.input.pinVal W j.val) 6971)))
      rw [sum]
      exact ofBits fun k => inputs.inputs j 10 k.val k.isLt

end Caller
end Ironwood.R1CS.Circuit.JoinSplit.FixedLookup
