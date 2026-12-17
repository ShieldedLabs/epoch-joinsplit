import Privacy.Propagation

/-! Read the two sumcheck coefficients directly from the retained wire.
On a change with fixed exit, undo the two-by-two mixing to obtain the
even and odd public weight readings used in the rank argument. -/
noncomputable section
namespace Ironwood.Privacy.RS.Query.Fold
open Concrete Offline DriftLab.Binary Ironwood.Commitment.Address
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {s : Outer.Schedule} {p : Plan} {c : Claim}

private theorem coeff (coins : Coins s) (k : Fin s.shape.depth)
    (i : Bits (k.val+1)) (j : Bits s.shape.m) :
    (layer coins k).2 (flat i j) = coins.coeff k i j := by
  rw [← Mask.address_val,layer]
  simp

private def term (q x : ℕ → F) (b : Bool) (a : ℕ) :=
  if b then (q (2*a+1) - q (2*a)) * (x (2*a+1) - x (2*a))
  else q (2*a) * x (2*a)

private theorem readStage (coins : Coins s) (k : Fin s.shape.depth)
    (t : Layer s.shape.m (k.val+1)) (m : Masks) (d : ℕ)
    (h : Matches p m d t) (b : Bool) :
    (if b then (observe coins k t (scatter m)).1.2 else (observe coins k t (scatter m)).1.1) =
      ∑ a ∈ Finset.range (2^s.shape.m * 2^k.val), term (layer coins k).2 (state p m d) b a := by
  have lookup (u : Bool) (i : Bits k.val) (j : Bits s.shape.m) :=
    coeff coins k (Fin.cons u i) j
  simp only [Ironwood.Commitment.Address.pair] at lookup
  rw [← Fin.sum_univ_eq_sum_range,← Equiv.sum_comp (Mask.address s.shape.m k.val),
    Fintype.sum_prod_type]
  unfold Matches at h
  cases b <;> simp [observe,select,Outer.Equation.dot,side,Mask.address_val,h,
    Ironwood.Commitment.Address.pair,term]
  all_goals
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    have l := lookup false i j
    have r := lookup true i j
    simp only [Bool.false_eq_true,ite_false,ite_true,Nat.add_zero] at l r
    simp only [l,r]

def message (i : Fin 13) (b : Bool) : Index :=
  if h : i.val < 4 then .inl (.inr (.inr ⟨⟨3-i.val,show 3-i.val < 4 by omega⟩,.inl b⟩))
  else if h₂ : i.val < 8 then .inr (.inl (.inr (.inr ⟨⟨7-i.val,show 7-i.val < 4 by omega⟩,.inl b⟩)))
  else .inr (.inr (.inl (.inr (.inr ⟨⟨12-i.val,show 12-i.val < 5 by omega⟩,.inl b⟩))))

set_option maxHeartbeats 1200000 in
private theorem readWire (p : Plan) (i : Fin 13) (m : Masks) (b : Bool) :
    p.wire (scatter m) (message i b) =
      ∑ a ∈ Finset.range (128*2^(12-i.val)), term (round i p).2 (state p m i.val) b a := by
  fin_cases i
  · exact readStage (p := p) p.first ⟨3,by decide⟩ (atDepth Plan.start p.first.r 4 (by decide)) m 0
      (start p m) b
  · exact readStage (p := p) p.first ⟨2,by decide⟩ (atDepth Plan.start p.first.r 3 (by decide)) m 1
      (down p m (start p m)) b
  · exact readStage (p := p) p.first ⟨1,by decide⟩ (atDepth Plan.start p.first.r 2 (by decide)) m 2
      (down p m (down p m (start p m))) b
  · exact readStage (p := p) p.first ⟨0,by decide⟩ (atDepth Plan.start p.first.r 1 (by decide)) m 3
      (down p m (down p m (down p m (start p m)))) b
  · exact readStage (p := p) p.second ⟨3,by decide⟩ (atDepth p.middle p.second.r 4 (by decide)) m 4
      (middle p m) b
  · exact readStage (p := p) p.second ⟨2,by decide⟩ (atDepth p.middle p.second.r 3 (by decide)) m 5
      (down p m (middle p m)) b
  · exact readStage (p := p) p.second ⟨1,by decide⟩ (atDepth p.middle p.second.r 2 (by decide)) m 6
      (down p m (down p m (middle p m))) b
  · exact readStage (p := p) p.second ⟨0,by decide⟩ (atDepth p.middle p.second.r 1 (by decide)) m 7
      (down p m (down p m (down p m (middle p m)))) b
  · exact readStage (p := p) p.third ⟨4,by decide⟩ (atDepth p.last p.third.r 5 (by decide)) m 8
      (last p m) b
  · exact readStage (p := p) p.third ⟨3,by decide⟩ (atDepth p.last p.third.r 4 (by decide)) m 9
      (down p m (last p m)) b
  · exact readStage (p := p) p.third ⟨2,by decide⟩ (atDepth p.last p.third.r 3 (by decide)) m 10
      (down p m (down p m (last p m))) b
  · exact readStage (p := p) p.third ⟨1,by decide⟩ (atDepth p.last p.third.r 2 (by decide)) m 11
      (down p m (down p m (down p m (last p m)))) b
  · exact readStage (p := p) p.third ⟨0,by decide⟩ (atDepth p.last p.third.r 1 (by decide)) m 12
      (down p m (down p m (down p m (down p m (last p m))))) b

variable {n : ℕ} (i : Fin 13) (z : Draws n)

def unpack (p : Plan) (g : Bool → F) (j : Fin 2) :=
  let r := (round i p).1
  (-(1-r)/r * g false + if j = 0 then 0 else (1-r) * g true) / (Draws.alpha z * gain i p)

def sums (p : Plan) : Masks →ₗ[F] (Fin 2 → F) where
  toFun m := unpack i z p (fun b => p.wire (scatter m) (message i b))
  map_add' x y := by
    funext j
    simp only [unpack,map_add,Pi.add_apply]
    split <;> ring
  map_smul' a x := by
    funext j
    simp only [unpack,map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split <;> ring

theorem sums_later (eq : Equations p c) (v) (j : Fin 13) (lt : i < j) :
    sums j z p (change i p v) = 0 := by
  funext a
  have zero (b) : p.wire (scatter (change i p v)) (message j b) = 0 := by
    rw [readWire]
    apply Finset.sum_eq_zero
    intro k _
    simp [term,vanishes i v eq (show i.val < j.val from lt)]
  change unpack j z p (fun b => p.wire (scatter (change i p v)) (message j b)) a = 0
  simp [unpack,zero]

private theorem nonzero (eq : Equations p c) : (round i p).1 ≠ 0 := by
  unfold round
  split
  · exact (eq.first _).1
  split
  · exact (eq.second _).1
  · exact (eq.third _).1

private theorem onPrefix (p : Plan) (v : Fin (recovery i).prefixSize → F) (b : Bool) :
    p.wire (scatter (change i p v)) (message i b) =
      ∑ a : Fin (recovery i).prefixSize, term (round i p).2 (state p (change i p v) i.val) b a.val := by
  have fits : (recovery i).prefixSize ≤ 128*2^(12-i.val) := by
    exact (show ∀ t : Fin 13, (recovery t).prefixSize ≤ 128*2^(12-t.val) by decide +kernel) i
  rw [readWire,Fin.sum_univ_eq_sum_range]
  symm
  apply Finset.sum_subset (Finset.range_mono fits)
  intro a _ ha
  simp only [Finset.mem_range] at ha
  simp [term,outside i v p (2*a) (by omega),outside i v p (2*a+1) (by omega)]

theorem sums_change (eq : Equations p c) (v : Fin (recovery i).prefixSize → F) (j : Fin 2) :
    sums i z p (change i p v) j =
      (∑ k, (round i p).2 (2*k.val+j.val) * v k) / (Draws.alpha z * gain i p) := by
  change unpack i z p (fun b => p.wire (scatter (change i p v)) (message i b)) j = _
  have hr := nonzero i eq
  have hs := sub_ne_zero.mpr (regular eq i).symm
  have hg : gain i p ≠ 0 := scale_ne eq i.isLt.le
  unfold unpack
  apply congrArg (· / _)
  fin_cases j <;> simp [onPrefix,Finset.mul_sum,← Finset.sum_add_distrib]
  all_goals
    apply Finset.sum_congr rfl
    intro a _
    have u := endpoint i v p 0 a
    have w := endpoint i v p 1 a
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_one,change,(pair i).injective.extend_apply,
      mul_div_cancel₀ _ hg] at u w
    simp [term,change,u,w]
    field_simp
    ring

end Ironwood.Privacy.RS.Query.Fold
