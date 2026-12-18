import Privacy.RSView

/-!
# Independent coordinates of the full field view

This is an analysis map. The actual wire sends 96 terminal values.
Here we keep all 128 and drop the 27 final-stage anchor answers and
the five right endpoints of the last fold. The slopes recover the
anchors backwards, and the terminal word and left endpoints determine
the right endpoints. This works even on a singular terminal system.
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

abbrev FinalIndex :=
  (Fin S₃.queries × Fin 31) ⊕
  (Σ i : Fin 5, Bool ⊕ Fin 27 ⊕ Fin (S₃.shape.fresh i.val)) ⊕
  (Σ i : Fin 4, Fin (S₃.shape.fresh i.succ.val)) ⊕ Fin 128

abbrev Index := StageIndex S₁ 16 ⊕ StageIndex S₂ 16 ⊕ FinalIndex
abbrev Wire := Index → F

theorem wire_size : Fintype.card Index = 2247 := by
  unfold Index FinalIndex
  simp only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin]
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

def finalRead (v : View) : FinalIndex → F
  | .inl (q,j) => v.2.2.2.1.1 q ((Ironwood.Coding.index 5).symm j.succ)
  | .inr (.inl ⟨i,.inl b⟩) =>
    if b then (v.2.2.2.1.2.2 i).1.2 else (v.2.2.2.1.2.2 i).1.1
  | .inr (.inl ⟨i,.inr (.inl j)⟩) => (v.2.2.2.1.2.2 i).2.1 j
  | .inr (.inl ⟨i,.inr (.inr j)⟩) => ((v.2.2.2.1.2.2 i).2.2 j).1
  | .inr (.inr (.inl ⟨i,j⟩)) => ((v.2.2.2.1.2.2 i.succ).2.2 j).2
  | .inr (.inr (.inr j)) => v.2.2.2.2 Fin.elim0 ((Ironwood.Coding.index 7).symm j)

private def finalStage : View →ₗ[F] (FinalIndex → F) where
  toFun := finalRead
  map_add' := by
    intro x y
    funext i
    rcases i with ⟨_,_⟩ | ⟨_,b|_|_⟩ | ⟨_,_⟩ | _ <;> first | rfl | cases b <;> rfl
  map_smul' := by
    intro a x
    funext i
    rcases i with ⟨_,_⟩ | ⟨_,b|_|_⟩ | ⟨_,_⟩ | _ <;> first | rfl | cases b <;> rfl

def independent (p : Plan) : View →ₗ[F] Wire where
  toFun v := Sum.elim (stage (s := S₁) (linkLane p.first) v.2.1)
    (Sum.elim (stage (s := S₂) (linkLane p.second) v.2.2.1) (finalStage v))
  map_add' := by
    intro x y
    funext i
    rcases i with i|i|i <;> simp only [Prod.snd_add,Prod.fst_add,map_add,Pi.add_apply] <;> rfl
  map_smul' := by
    intro a x
    funext i
    rcases i with i|i|i <;> simp only [Prod.smul_snd,Prod.smul_fst,map_smul,Pi.smul_apply,RingHom.id_apply] <;> rfl

def Plan.wire (p : Plan) := (independent p).comp p.view

end Ironwood.Privacy.RS.Concrete
