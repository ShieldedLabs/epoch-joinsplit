import Privacy.Supported

/-! Link the RSM2 circuit and checked layout to the privacy sender.
Trim only omitted witness pairs. Each mask is installed at its own
marked slot, disjoint from every witness, pad and helper read. -/
noncomputable section
namespace Ironwood.Boundary.Placement.Checked
open Ironwood.Composition Ironwood.Privacy Ironwood.Privacy.Bridge Ironwood.Inner
open scoped Classical

variable (p : Checked) {C : R1CS.ChipCircuit} (kernel : Certified C)
    (x : Security.Public) (w : R1CS.Witness C.numWords)

def rsBits {n : ℕ} (v : R1CS.Witness n) := unpackWords (trim p.data v)

def rsWord {n : ℕ} (v : R1CS.Witness n) :=
  place p.layout (DriftLab.Frobenius.pack gf128TraceBasis (p.rsBits v))

def rsScatter : (Fin 3597 → GF128) →ₗ[GF128] Word :=
  Mask.scatter.comp (LinearMap.pi fun i : Mask.Addresses 16 4 13 =>
    LinearMap.proj (Mask.Weights.slot i))

theorem rsSeparated : Separated p.layout := p.distinct.separated

/-- Opening data at all private, pad and helper addresses are unchanged
by adding the mask. The mask functional itself may change. -/
theorem rsMasked {I : Circuit} {v : Packed} {t : Seeds → Word}
    (clear : Placed p.layout I v t) (r : Seeds → Fin 3597 → GF128) :
    Placed p.layout I v (fun a => t a + rsScatter (r a)) := by
  have same (a : Seeds) (j : Slot) (h : Bridge.Available j) :
      get (t a + rsScatter (r a)) j = get (t a) j := by
    change get (t a) j + (if h : Mask.marked 13 (Commitment.Address.flat j.1 j.2)
      then r a (Mask.Weights.slot ⟨j,h⟩) else 0) = _
    rw [dite_eq_right h,add_zero]
  have sep := p.rsSeparated
  constructor
  · intro a
    refine Eq.trans ?_ (clear.packed a)
    funext i
    change Layout.restore _ _ _ _ = Layout.restore _ _ _ _
    unfold Layout.restore
    split
    · rfl
    · cases e : p.layout.privateAt i with
      | none => rfl
      | some j => exact same a j (sep.witness i j e)
  · exact fun a => (sep.pads _ _ (same a)).trans (clear.pads a)
  · exact fun a => (same a _ sep.r).trans (clear.first a)
  · exact fun a => (same a _ sep.s).trans (clear.second a)
  · exact fun a => (same a _ sep.c).trans (clear.helper a)

theorem rsInstall {n : ℕ} (v : R1CS.Witness n) (a : Seeds) (r : Fin 3597 → GF128)
    (i : Mask.Addresses 16 4 13) :
    get (p.rsWord v a + rsScatter r) i.val = r (Mask.Weights.slot i) := by
  have disjoint : ¬∃ j : Part p.layout, j.slot = i.val := by
    rintro ⟨j,eq⟩
    exact p.distinct.free j (eq.symm ▸ i.property)
  have zero : get (p.rsWord v a) i.val = 0 := by
    exact Function.extend_apply' _ _ _ disjoint
  change get (p.rsWord v a) i.val + (if h : Mask.marked 13
    (Commitment.Address.flat i.val.1 i.val.2) then r (Mask.Weights.slot ⟨i.val,h⟩) else 0) = _
  rw [zero,zero_add,dite_eq_left i.property]

variable (coverage : covers p.data C)
    (sat : C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor kernel.certificate.publicSize x) w)
include coverage sat

theorem rsStatement :
    DriftLab.R1CS.statement (binary kernel.dimensions x) (fun _ => p.rsBits w) () (p.rsBits w) :=
  statement_of_satisfies kernel.dimensions kernel.certificate.publicSize x _
    (trim_satisfies kernel coverage sat)

theorem rsPlaced (k : InnerTape) :
    Placed p.layout (binary kernel.dimensions x)
      (k.proof (binary kernel.dimensions x) (p.rsBits w)).2 (p.rsWord w) :=
  p.distinct.placed (publicPrefix kernel.dimensions x)
    (p.rsStatement kernel x w coverage sat) (p.supported w) k

end Ironwood.Boundary.Placement.Checked
