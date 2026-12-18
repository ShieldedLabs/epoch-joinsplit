import Privacy.Positions
import Privacy.Translation

/-! The same pair of mask addresses supplies the public weight pivots
and the private changes used to solve the two sumcheck equations. -/
noncomputable section
namespace Ironwood.Privacy.RS.Query
open Concrete Drift.Probability
open scoped Classical
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

namespace Fold
variable (i : Fin 13)

def layer {s : Outer.Schedule} (c : Coins s) (j : Fin s.shape.depth) : F × (ℕ → F) :=
  (c.r j, fun a =>
    if h : a < 2^s.shape.m * 2^(j.val+1) then
      let pos := (Mask.address s.shape.m (j.val+1)).symm ⟨a,h⟩
      c.coeff j pos.1 pos.2
    else 0)

def round (p : Plan) : F × (ℕ → F) :=
  if h : i.val < 4 then layer p.first ⟨3-i.val,show 3-i.val < 4 by omega⟩
  else if h₂ : i.val < 8 then layer p.second ⟨7-i.val,show 7-i.val < 4 by omega⟩
  else layer p.third ⟨12-i.val,show 12-i.val < 5 by omega⟩

def challenge (p : Plan) (d : ℕ) := if h : d < 13 then (round ⟨d,h⟩ p).1 else 0

def scale (p : Plan) (d : ℕ) := ∏ j ∈ Finset.range d, (1 - challenge p j)

def gain (p : Plan) := scale p i.val

def finish (p : Plan) (x : Fin 128 → F) : Masks :=
  Function.extend terminal (fun a => x a / scale p 13) 0

def change (p : Plan) (v : Fin (recovery i).prefixSize → F) : Masks :=
  Function.extend (pair i) (fun x =>
    let r := (round i p).1
    let v := v x.2
    (if x.1 = 0 then -r/(1-r)*v else v) / gain i p) 0

/-- Lifting along the even ancestors and folding forward cancels the
gain. The odd endpoint is the prescribed direction and the exit is fixed. -/
theorem change_effect (p : Plan) (v : Fin (recovery i).prefixSize → F) (a : Fin (recovery i).prefixSize)
    (hg : gain i p ≠ 0) (hr : (round i p).1 ≠ 1) :
    let r := (round i p).1
    let endpoint := fun b => gain i p * change i p v (pair i (b,a))
    endpoint 1 = v a ∧ (1-r)*endpoint 0 + r*endpoint 1 = 0 := by
  have nz := sub_ne_zero.mpr (Ne.symm hr)
  simp only [change,(pair i).injective.extend_apply,mul_div_cancel₀ _ hg]
  simp [← mul_assoc,mul_div_cancel₀ _ nz]

end Fold

/-- Split the ideal tape into ordinary challenges, one mask multiplier,
and the 2,696 public weights. This indexing is shared by every fold. -/
abbrev Draws (n : ℕ) := Crossing.Input (2696+(n+1))

namespace Draws
variable {n : ℕ} (z : Draws n)
def ordinary : Crossing.Input n := fun j => z (Fin.natAdd _ j.castSucc)
def alpha := z (Fin.natAdd _ (Fin.last n))
def weights : Masks := fun j => z (Fin.castAdd _ j)
end Draws

/-- Draw labels refer to the unconditioned tape. Only the OOD draws
and public weights used together in one block need distinct labels. -/
structure Block (n : ℕ) (i : Fin 13) where
  positions : Fold.Positions i
  points : Fin ((Fold.recovery i).probes * (Fold.recovery i).bits) ↪ Fin n

namespace Block
variable {n : ℕ} {i : Fin 13} (b : Block n i) (plan : Draws n → Plan)

def corrections := (Fold.corrections b.positions.sites b.positions.old (Fold.profile i).property
  b.positions.pass).choose

theorem preserves (j) :
    let x := Fold.grid i (Fold.direction i b.corrections j)
    Fold.openings b.positions.sites x = 0 ∧ b.positions.old x = 0 ∧
      ∀ l, (Fold.recovery i).lanes ≤ l.val → x l = 0 :=
  (Fold.corrections b.positions.sites b.positions.old (Fold.profile i).property b.positions.pass).choose_spec j

def labels : (Fin ((Fold.recovery i).probes * (Fold.recovery i).bits) ⊕ Fin 2696) ↪ Fin (2696+(n+1)) :=
  ((b.points.trans Fin.castSuccEmb).sumMap (Function.Embedding.refl _)).trans
    ((Equiv.sumComm _ _).trans finSumFinEquiv).toEmbedding

def source : Fin (Fold.recovery i).size ↪ Fin (2696+(n+1)) :=
  let f : Fin (2*(Fold.recovery i).free) ↪ Fin 2696 :=
    finProdFinEquiv.symm.toEmbedding.trans (Fold.pivots i)
  finSumFinEquiv.symm.toEmbedding.trans (((Function.Embedding.refl _).sumMap f).trans b.labels)

/-- Project Q onto the free directions with selected weights set to zero.
On a vanishing denominator division returns zero, so the translation
retains the original uniform weights even on these refused tapes. -/
def background (z : Draws n) (t : Fin (2*(Fold.recovery i).free)) : F :=
  let p := plan z
  let x : Fin 2 × Fin (Fold.recovery i).free := finProdFinEquiv.symm t
  let q := (Fold.round i p).2
  (∑ a : Fin (Fold.recovery i).prefixSize,
    q (2*a.val + x.1.val) * Fold.direction i b.corrections x.2 a) / (Draws.alpha z * Fold.gain i p)

def inputs := translate b.source (b.background plan)
def system := Fold.matrix i b.corrections
def bad := Crossing.deficient b.system

theorem failure :
    (Draw.uniform (Draws n)).prob (fun z => b.bad (b.inputs plan z)) ≤ (2:ℝ)^19 / 2^256 := by
  unfold inputs
  rw [uniform b.source (b.background plan) b.bad]
  exact Fold.rankLoss i b.corrections

end Block
end Ironwood.Privacy.RS.Query
