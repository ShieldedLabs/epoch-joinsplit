import Privacy.Local

/-! Read the rank matrix in the order used by the sender. An OOD
coordinate is a raw tape draw. Each sumcheck entry uses the weight
of one marked ancestor and a shift evaluated on the erased tape. -/
noncomputable section
namespace Ironwood.Privacy.RS.Query
open Crossing
open scoped Classical
private theorem unpack {d m n : ℕ} {f : Fin m → Form d} {e : Form.Slot f ≃ Fin n}
    (x : Input n) (i : Fin m) (l : Fin d) (a : Form d) (h : f i = a)
    (label : Fin a.width → Fin n)
    (loc : ∀ k, e.symm (label k) = ⟨i,Fin.cast (congrArg Form.width h.symm) k⟩) :
    Form.system f e x i l = a.read (fun k => x (label k)) l := by
  subst a
  have labels (k) : label k = e ⟨i,k⟩ := (e.symm_apply_eq.mp (loc k))
  simp_rw [labels]
  rfl

namespace Fold
variable {s : Fold} (h : s.Valid) (w : Directions s.pivot) (x : Input s.size)

theorem pointEntry (j : Fin s.probes) (l : Fin s.free) :
    system h w x (Fin.castAdd 2 j) l =
      reading (w.coeff l) (fun k => x (Fin.castAdd _ (finProdFinEquiv (j,k)))) := by
  refine unpack (f := equations h w) (e := slots h w) x _ _ (ood w h.1 ?_) ?_
    (fun k => Fin.castAdd _ (finProdFinEquiv (j,k))) ?_
  · obtain ⟨_,_,_,_,_,_,_,both⟩ := h
    intro i; obtain ⟨⟨u,a⟩,⟨v,b⟩⟩ := both i; exact ⟨u,v,a,b⟩
  · simp [equations]
  intro k
  dsimp only [slots]
  rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply _ finSumFinEquiv]
  simp only [finSumFinEquiv_symm_apply_castAdd,Equiv.sumCongr_symm,Equiv.sumCongr_apply,
    Sum.map_inl,Equiv.symm_trans_apply,Equiv.symm_apply_apply]
  rfl

theorem weightEntry (j : Fin 2) (l : Fin s.free) :
    system h w x (Fin.natAdd s.probes j) l =
      x (Fin.natAdd (s.probes*s.bits) (finProdFinEquiv (j,l))) := by
  refine unpack (f := equations h w) (e := slots h w) x _ _ (linear ?_) ?_
    (fun k => Fin.natAdd _ (finProdFinEquiv (j,k))) ?_
  · have := h.2.2.1; unfold forms at this; omega
  · simp [equations]
  intro k
  dsimp only [slots]
  rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply _ finSumFinEquiv]
  simp only [Equiv.sumCongr_symm,Equiv.sumCongr_apply,
    Sum.map_inr,Equiv.symm_trans_apply,Equiv.symm_apply_apply,
    finSumFinEquiv_symm_apply_natAdd]
  rfl

end Fold

namespace Block
open Fold
variable {n : ℕ} {i : Fin 13} (b : Block n i) (plan : Draws n → Concrete.Plan) (z : Draws n)

def point (j : Fin (recovery i).probes) : Input (recovery i).bits :=
  fun k => z (b.labels (.inl (finProdFinEquiv (j,k))))

def erased := eraseWeights b.source z

theorem sourceWeight (j : Fin 2 × Fin (recovery i).free) :
    b.source (Fin.natAdd _ (finProdFinEquiv j)) = Fin.castAdd (n+1) (pivots i j) := by
  simp [source,labels]

theorem onPoints (j : Fin (recovery i).probes) (l : Fin (recovery i).free) :
    b.system (b.inputs plan z) (Fin.castAdd 2 j) l =
      reading (((recovery i).directions (valid i) b.corrections).coeff l) (b.point z j) := by
  unfold system matrix
  rw [pointEntry]
  congr 1
  funext k
  simp [inputs,translate,source,point]

theorem onWeights (j : Fin 2) (l : Fin (recovery i).free) :
    b.system (b.inputs plan z) (Fin.natAdd (recovery i).probes j) l =
      Draws.weights z (pivots i (j,l)) + b.background plan (b.erased z) (finProdFinEquiv (j,l)) := by
  unfold system matrix
  rw [weightEntry]
  simp [inputs,translate,sourceWeight,Draws.weights,erased]

theorem erased_at (t : Fin (2696+(n+1))) :
    b.erased z t = if ∃ j, Fin.castAdd (n+1) (pivots i j) = t then 0 else z t := by
  have eq : (∃ j, b.source (Fin.natAdd ((recovery i).probes*(recovery i).bits) j) = t) ↔
      ∃ j, Fin.castAdd (n+1) (pivots i j) = t := by
    constructor
    · rintro ⟨j,hj⟩
      obtain ⟨a,rfl⟩ := (finProdFinEquiv (m := 2) (n := (recovery i).free)).surjective j
      exact ⟨a,(b.sourceWeight a).symm.trans hj⟩
    · rintro ⟨j,hj⟩
      exact ⟨_,(b.sourceWeight j).trans hj⟩
  simp only [erased,eraseWeights,eq]

theorem difference : Draws.weights z - Draws.weights (b.erased z) =
    Function.extend (pivots i) (fun j => Draws.weights z (pivots i j)) 0 := by
  funext t
  by_cases hit : t ∈ Set.range (pivots i)
  · obtain ⟨j,rfl⟩ := hit
    rw [(pivots i).injective.extend_apply]
    simp [Draws.weights,erased_at]
  rw [Function.extend_apply' _ _ _ hit]
  simp [Draws.weights,erased_at,show ¬∃ j, pivots i j = t from hit]

private theorem erased_front (k : Fin (n+1)) :
    b.erased z (Fin.natAdd _ k) = z (Fin.natAdd _ k) := by
  rw [erased_at,ite_eq_right]
  rintro ⟨j,h⟩
  have e := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd] at e
  omega

theorem ordinary_erased : Draws.ordinary (b.erased z) = Draws.ordinary z := by
  funext k
  exact b.erased_front z k.castSucc

theorem alpha_erased : Draws.alpha (b.erased z) = Draws.alpha z := by
  exact b.erased_front z (Fin.last n)

end Block
end Ironwood.Privacy.RS.Query
