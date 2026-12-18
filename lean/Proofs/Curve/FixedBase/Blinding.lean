import Proofs.Curve.FixedBase.Returns

/-! Two viewing keys, four note commitments and two nullifiers add a
fixed-base blinder to a point already present in the caller. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.Blinding
open TransferInputs TransferInputs.TransferAddition TransferPrf FixedLookup PositionalPorts
open RecoveryJoinSplit
open RecoveryJoinSplit.Orchard (parameters)
open RecoveryJoinSplit.PallasGroup (forget_onCurve)
local instance : Fact baseModulus.Prime := ⟨Tangent.basePrime⟩
attribute [local irreducible] parameters expandSeed Point.scale sinsemillaHash Point.add
  keys openNote material noteOperands permutation psi
set_option maxRecDepth 1024

inductive Kind
  | view (internal : Bool)
  | note (i : Fin 4)
  | nf (i : Fin 2)

def kind : Fin 8 → Kind
  | ⟨0,_⟩ => .view false
  | ⟨1,_⟩ => .view true
  | ⟨i+2,_⟩ => if h : i<4 then .note ⟨i,h⟩ else .nf ⟨i-4,by omega⟩

def pair (s : Statement) (t : Transfer) : Kind → Point × Point
  | .view b => viewPair s t b
  | .note j => notePair s t j
  | .nf j => nfPair t j

private theorem finite {p : Point} (h : Orchard.finiteCurvePoint p) : p.onCurve := by
  cases p with
  | identity => trivial
  | affine _ _ => exact h.2

private theorem scaled (base : Fin 4) (n : Nat) :
    (((ParameterCheck.bases parameters).get base).scale (RecoveryJoinSplit.scalar n)).onCurve := by
  rw [← asStatement]
  exact forget_onCurve _

theorem curves (s : Statement) (t : Transfer) (u : Kind) :
    (pair s t u).1.onCurve ∧ (pair s t u).2.onCurve := by
  cases u with
  | view b =>
    exact ⟨NoteInput.hashCurve (finite Orchard.fixedBasesOnCurve.2.2.2.2.1)
      (TransferHash.keyMessage (keys parameters t.spendingKey)),
      scaled 1 (NoteParent.digest (material s t (.key (if b then 3 else 2))))⟩
  | note j =>
    let v := noteOperands s t j
    exact ⟨NoteInput.hashCurve (finite Orchard.fixedBasesOnCurve.2.2.2.2.2)
      (TransferHash.noteMessage v.1 v.2.1 v.2.2), scaled 2 (NoteParent.digest (material s t (.randomness j)))⟩
  | nf j =>
    let i := t.inputs j
    exact ⟨NoteInput.openNoteCurve i.toOpening
      (NoteInput.recipient (keys parameters t.spendingKey) i.toInputNote) i.rho,
      scaled 3 (permutation t j+psi t j).val⟩

structure Site where
  fixed : Caller
  left : Nat
  square : Nat
  result : Nat

def site (g : RootGroups) (notes : ChipGroup) (cm : Nat) : Kind → Site
  | .view b => ⟨Caller.view g b,4352,g.pins.externalIvk-765,
      if b then g.pins.internalIvk else g.pins.externalIvk⟩
  | .note j => ⟨Caller.note notes cm j,2624,cm-255,cm⟩
  | .nf j => ⟨Caller.nullifier g j,g.pins.inputCmx,g.pins.nf-255,g.pins.nf⟩

structure Ready (a : Site) (p : Point × Point) {n} (W : Witness n) : Prop where
  left : PointAt (a.fixed.group.pinVal W a.fixed.index) a.left p.1
  right : PointAt (a.fixed.group.pinVal W a.fixed.index) a.fixed.result p.2
  square : ∀ k : Fin 255, a.fixed.group.pinVal W a.fixed.index (a.square+k.val) = squareBit p.1 k.val
  result : PointAt (a.fixed.group.pinVal W a.fixed.index) a.result (p.1.add p.2)

private theorem splitPoint {p : Point} {w : Nat → Bool} {pin}
    (x : ∀ k : Fin 255, w (pin+k.val) = p.extract.val.testBit k.val)
    (y : ∀ k : Fin 255, w (pin+255+k.val) = pointBit p (255+k.val)) : PointAt w pin p := by
  intro k
  by_cases h : k.val<255
  · have eq : p.extract = (PointAddition.coordinates p).1 := by cases p <;> rfl
    simp only [PointFrame.coordBit,h,ite_true,←eq]
    exact x ⟨k.val,h⟩
  · let j : Fin 255 := ⟨k.val-255, by omega⟩
    have e : 255+j.val=k.val := by dsimp [j]; omega
    have bit := y j
    rw [Nat.add_assoc,e,pointBit,Fin.ofNat_val_eq_self] at bit
    exact bit

private theorem viewX (s : Statement) (t : Transfer) (b : Bool) :
    let p := viewPair s t b
    let k := keys parameters t.spendingKey
    (p.1.add p.2).extract = if b then k.internalIvk else k.externalIvk := by
  unfold viewPair material keys
  cases b <;> rfl

private theorem noteSum (s : Statement) (t : Transfer) (j : Fin 4) :
    let p := notePair s t j
    let o := noteOperands s t j
    p.1.add p.2 = (openNote parameters o.1 o.2.1 o.2.2).1 := by
  unfold notePair material openNote
  rfl

private theorem nfX (t : Transfer) (j : Fin 2) :
    let p := nfPair t j
    (p.1.add p.2).extract = (RootWitness.opened t j).nf := by
  unfold nfPair permutation psi
  rfl

variable {C : ChipCircuit} {g : RootGroups} {s : Statement} {t : Transfer} {W : Witness C.numWords}
  {cm : Nat} {notes : ChipGroup}

/-- The key and nullifier outputs expose x, with y in the next 255 pins.
Note commitments expose both coordinates together. -/
theorem ready (key : KeyParent.Values ⟨g.pins.externalIvk,g.pins.internalIvk⟩ s t (g.keys.pinVal W 0))
    (args : ∀ j : Fin 4, NoteParent.Values cm s t j (notes.pinVal W j.val))
    (inputs : TransferInputs.Placed g s t W) (u : Kind) :
    Ready (site g notes cm u) (pair s t u) W := by
  cases u with
  | view b =>
    have left := Caller.ofBits (w := g.keys.pinVal W 0) (pin := 4352) (p := (viewPair s t false).1)
      (fun k => key 17 k.val k.isLt)
    cases b
    · refine ⟨left,Caller.ofBits (fun k => key 12 k.val k.isLt),fun k => key 14 k.val k.isLt,
        splitPoint ?_ (fun k => key 15 k.val k.isLt)⟩
      intro k
      rw [pair,viewX]
      exact key 10 k.val k.isLt
    · refine ⟨left,Caller.ofBits (fun k => key 13 k.val k.isLt),fun k => key 14 k.val k.isLt,
        splitPoint ?_ (fun k => key 16 k.val k.isLt)⟩
      intro k
      rw [pair,viewX]
      exact key 11 k.val k.isLt
  | note j =>
    refine ⟨Caller.ofBits (fun k => args j 10 k.val k.isLt),Caller.ofBits (fun k => args j 8 k.val k.isLt),
      fun k => args j 9 k.val k.isLt,?_⟩
    rw [pair,noteSum]
    exact Caller.ofBits fun k => args j 7 k.val k.isLt
  | nf j =>
    have v := inputs.inputs j
    refine ⟨Caller.ofBits ?_,Caller.ofBits (fun k => v 10 k.val k.isLt),fun k => v 11 k.val k.isLt,
      splitPoint ?_ (fun k => v 12 k.val k.isLt)⟩
    · intro k
      have h := v 8 k.val (by change k.val < 765; omega)
      simp only [inputData,noteReturn,k.isLt,ite_true] at h
      exact h
    · intro k
      rw [pair,nfX]
      exact v 9 k.val k.isLt

end Ironwood.R1CS.Circuit.JoinSplit.Blinding
