import Privacy.RSView
import Boundary.Placement

/-!
# The tight field transcript

The first two sets of openings keep the folded value passed to the
following stage and the fifteen nonzero-index lanes. The last set omits lane zero, which is
determined by the terminal table. Its first 32 entries are themselves
determined by the last projections. The announcement is redundant too.
The replay check below protects all omitted coordinates.
-/
noncomputable section
namespace Ironwood.Privacy.RS.Concrete
open Drift.Core DriftLab Binary Ironwood.Composition
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

abbrev RoundIndex (s : Outer.Schedule) (i : Fin s.shape.depth) :=
  Bool ⊕ Fin s.shape.anchors ⊕ (Fin (s.shape.fresh i.val) × Bool)

abbrev StageIndex (s : Outer.Schedule) (lanes : ℕ) :=
  (Fin s.queries × Fin lanes) ⊕ Fin s.shape.anchors ⊕ (Σ i, RoundIndex s i)

abbrev Index := StageIndex S₁ 16 ⊕ StageIndex S₂ 16 ⊕ StageIndex S₃ 31 ⊕ Fin 96
abbrev Wire := Index → F

private theorem stageSize (s : Outer.Schedule) (lanes : ℕ) :
    Fintype.card (StageIndex s lanes) = s.queries * lanes +
      (s.shape.anchors + ∑ i : Fin s.shape.depth, (2 + (s.shape.anchors + s.shape.fresh i.val * 2))) := by
  simp [StageIndex,RoundIndex,Fintype.card_sigma]

theorem wire_size : Fintype.card Index = 2247 := by
  unfold Index
  rw [Fintype.card_sum, stageSize, Fintype.card_sum, stageSize, Fintype.card_sum, stageSize, Fintype.card_fin]
  decide +kernel

def readField {s : Outer.Schedule} {n : ℕ} (lane : Fin n → Leaf s →ₗ[F] F)
    (v : Disclosure s) : StageIndex s n → F
  | .inl (q,j) => lane j (v.1 q)
  | .inr (.inl j) => v.2.1 j
  | .inr (.inr ⟨i,.inl b⟩) => if b then (v.2.2 i).1.2 else (v.2.2 i).1.1
  | .inr (.inr ⟨i,.inr (.inl j)⟩) => (v.2.2 i).2.1 j
  | .inr (.inr ⟨i,.inr (.inr (j,b))⟩) =>
      if b then ((v.2.2 i).2.2 j).2 else ((v.2.2 i).2.2 j).1

private def stage {s : Outer.Schedule} {n : ℕ} (lane : Fin n → Leaf s →ₗ[F] F) :
    Disclosure s →ₗ[F] (StageIndex s n → F) where
  toFun := readField lane
  map_add' := by
    intro x y
    funext i
    rcases i with ⟨q,j⟩ | _ | ⟨_,b|_|⟨_,b⟩⟩
    · exact map_add (lane j) _ _
    all_goals first | rfl | cases b <;> rfl
  map_smul' := by
    intro a x
    funext i
    rcases i with ⟨q,j⟩ | _ | ⟨_,b|_|⟨_,b⟩⟩
    · exact map_smul (lane j) _ _
    all_goals first | rfl | cases b <;> rfl

/-- Lane zero is replaced by the folded evaluation on the wire.
Challenge indices count remaining folds, hence the reversal. -/
def linkLane {s : Outer.Schedule} (c : Coins s) (j : Fin (2^s.shape.depth)) :
    Leaf s →ₗ[F] F :=
  if j.val = 0 then
    ∑ i : Bits s.shape.depth, basis (c.r ∘ Fin.rev) i • (LinearMap.proj i : Leaf s →ₗ[F] F)
  else LinearMap.proj ((Ironwood.Coding.index _).symm j)

def independent (p : Plan) : View →ₗ[F] Wire where
  toFun v := Sum.elim (stage (s := S₁) (linkLane p.first) v.2.1)
    (Sum.elim (stage (s := S₂) (linkLane p.second) v.2.2.1)
      (Sum.elim (stage (s := S₃) (fun j => LinearMap.proj ((Ironwood.Coding.index 5).symm j.succ)) v.2.2.2.1)
        (fun j => v.2.2.2.2 Fin.elim0 ((Ironwood.Coding.index 7).symm ⟨32 + j.val, by omega⟩))))
  map_add' := by
    intro x y
    funext i
    rcases i with i|i|i|i <;> simp only [Prod.snd_add,
      Prod.fst_add,map_add,Pi.add_apply] <;> rfl
  map_smul' := by
    intro x y
    funext i
    rcases i with i|i|i|i <;> simp only [Prod.smul_snd,
      Prod.smul_fst,map_smul,Pi.smul_apply,RingHom.id_apply] <;> rfl

/-- Flat address 99 × 4096, in the same increasing order as the weights. -/
def spare : Fin 2248 :=
  Mask.Weights.order.symm ⟨⟨405504,by decide⟩,
    (Boundary.Placement.reserved_iff 13 405504).mp (by decide +kernel)⟩

private theorem square_size (K I : Type) [Fintype K] [Fintype I] [DecidableEq I]
    (n : ℕ) (h : Fintype.card I + 1 = n) :
    Fintype.card (Fin n → K) = Fintype.card ((I → K) × K) := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,← pow_succ,h]

namespace Plan
variable (p : Plan) (c : Claim)

def wire := (independent p).comp p.view

def square : Masks →ₗ[F] Wire × F :=
  (p.wire.comp scatter).prod (LinearMap.proj spare)

/-- The field test alone. No leaf or hash assumption enters. -/
def FullRank : Prop := ∀ r, p.square r = 0 → r = 0

/-- All conditions concern public linear maps on a fixed tape.
Full rank alone says nothing about movement at an unopened leaf. -/
structure Check : Prop where
  rank : p.FullRank
  replay : ∀ x, c.form x = 0 → ∀ r, p.wire (x - scatter r) = 0 →
    p.view (x - scatter r) = 0
  moves : ∀ r, p.square r = (0,1) →
    let v := scatter r
    p.tape.first.Moves v ∧ p.tape.middle.Moves v ∧ p.tape.last.Moves v

variable {p c}
namespace FullRank
variable (ok : p.FullRank)
include ok

theorem bijective : Function.Bijective p.square := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y h
    exact sub_eq_zero.mp (ok _ (by rw [map_sub,h,sub_self]))
  · exact square_size F Index _ (by rw [wire_size])

/-- For every offset, fixing the spare leaves exactly one assignment
of the other masks for each possible independent transcript. -/
theorem unique (x : Word) (y : Wire) (a : F) :
    ∃! r : Masks, p.wire (x + scatter r) = y ∧ r spare = a := by
  obtain ⟨r,hr⟩ := ok.bijective.2 (y - p.wire x,a)
  change (p.wire (scatter r),r spare) = _ at hr
  obtain ⟨h,e⟩ := Prod.mk.inj hr
  refine ⟨r,⟨by rw [map_add,h,add_sub_cancel],e⟩,?_⟩
  rintro s ⟨hs,ha⟩
  apply ok.bijective.1
  rw [map_add] at hs
  exact Prod.ext (show p.wire (scatter s) = p.wire (scatter r) by rw [h,← hs,add_sub_cancel_left])
    (ha.trans e.symm)

end FullRank

/-- Translate the dummy word's masks to match the real field view.
The solution at (0,1) gives one shared hidden direction for all trees. -/
theorem Check.privacy (ok : p.Check c) (l : Log (Trees.Oracle F)) (D : View → Trees.Observer F)
    (x : Word) (hx : c.form x = c.target)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ y, Trees.Limited b (D y)) :
    |p.tape.real l D x - p.tape.simulateFrom l D c.dummy| ≤ ((a:ℝ) + b) / (2:ℝ)^128 := by
  apply p.tape.between l D x c.dummy _ _ prior cap
  · obtain ⟨r,e⟩ := ok.rank.bijective.2 (0,1)
    have h : p.wire (scatter r) = 0 := congrArg Prod.fst e
    have full := ok.replay 0 (map_zero _) r (by rw [map_sub,map_zero,h,sub_self])
    rw [zero_sub,map_neg,neg_eq_zero] at full
    exact ⟨r,full,ok.moves r e⟩
  · let delta := x - c.dummy
    have same : c.form delta = 0 := by unfold delta; rw [map_sub,hx,c.solves x hx,sub_self]
    obtain ⟨r,e⟩ := ok.rank.bijective.2 (p.wire delta,0)
    have h : p.wire (scatter r) = p.wire delta := congrArg Prod.fst e
    have full := ok.replay delta same r (by rw [map_sub,h,sub_self])
    rw [map_sub,sub_eq_zero] at full
    exact ⟨r,full.symm.trans (map_sub p.view x c.dummy)⟩

end Plan
end Ironwood.Privacy.RS.Concrete
