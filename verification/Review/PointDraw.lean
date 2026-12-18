import Privacy.Points

/-! The sender draws entry points and fresh probes as whole vectors.
The privacy proof reads their coordinates from a single uniform tape.
Every interval ends exactly where the next one starts. -/
noncomputable section
namespace Review.Fields.PointDraw
open DriftLab Ironwood Outer Binary Folding
open Privacy.RS Privacy.RS.Concrete Privacy.RS.Query OOD Finset
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

abbrev Batch (K : Type) (s : Schedule) :=
  Pins K s.shape × (∀ i : Fin s.shape.depth, Points K s.shape i.val)

def read (s : Schedule) (d : ℕ) (x : Crossing.Input OOD.count) : Batch F s :=
  (entryPoints s (stream x) d,freshPoints s (stream x) d)

abbrev Blocks (K : Type) := Batch K S₁ × Batch K S₂ × Batch K S₃

def unpack (x : Crossing.Input OOD.count) : Blocks F :=
  (read S₁ 0 x,read S₂ 4 x,read S₃ 8 x)

private def Agree (x y : ℕ → F) (n : ℕ) := ∀ i < n, x i = y i

private theorem segment {x y : ℕ → F} {start k m n : ℕ} (prev : Agree x y start)
    (eq : ∀ j : Fin k, point x (start+(j.val+1)*(n+m)) m n =
      point y (start+(j.val+1)*(n+m)) m n) :
    Agree x y (start+k*(n+m)) := by
  induction k with
  | zero => simpa using prev
  | succ k ih =>
    have before := ih fun j => eq j.castSucc
    intro i hi
    by_cases done : i < start+k*(n+m)
    · exact before i done
    rw [Nat.succ_mul] at hi
    let j : Fin (n+m) := ⟨i-(start+k*(n+m)),by omega⟩
    have h := congrArg (fun p : Point F m n => Fin.append p.1 p.2) (eq (Fin.last k))
    simp only [flatten,Fin.val_last,Nat.succ_mul] at h
    have atJ := congrFun h j
    simp only [OOD.suffix,j] at atJ
    convert atJ using 1 <;> congr 1 <;> omega

/-- Count each entry batch once, then cross one fresh interval per fold.
The index used by the sender counts down, while the cursor counts up. -/
private theorem advance {s : Schedule} {d : ℕ} {x y : Crossing.Input OOD.count}
    (entryEnd : ∀ j : Fin s.shape.anchors,
      anchorEnd d j.val = cursor d + (j.val+1)*(s.shape.depth+s.shape.m))
    (step : ∀ i : Fin s.shape.depth,
      let k := Fold.depth (s := s) d i
      let base := cursor k + entry k * (20-k)
      base = cursor k + (if k = d then s.shape.anchors*(s.shape.depth+s.shape.m) else 0) ∧
      19-k = i.val+s.shape.m ∧ fresh k = s.shape.fresh i.val)
    (prev : Agree (stream x) (stream y) (cursor d))
    (eq : read s d x = read s d y) :
    Agree (stream x) (stream y) (cursor (d+s.shape.depth)) := by
  obtain ⟨pins,probes⟩ := Prod.mk.inj eq
  have init : Agree (stream x) (stream y)
      (cursor d+s.shape.anchors*(s.shape.depth+s.shape.m)) := by
    apply segment prev
    intro j
    rw [← entryEnd]
    exact congrFun pins j
  suffices go : ∀ k ≤ s.shape.depth, Agree (stream x) (stream y) (cursor (d+k)) from go _ le_rfl
  intro k hk
  induction k with
  | zero => exact prev
  | succ k ih =>
    let i : Fin s.shape.depth := ⟨s.shape.depth-(k+1),by omega⟩
    have index : Fold.depth (s := s) d i = d+k := by unfold Fold.depth; dsimp [i]; omega
    have sizes := step i
    dsimp only at sizes
    rw [index] at sizes
    obtain ⟨base,width,num⟩ := sizes
    have before : Agree (stream x) (stream y) (cursor (d+k)+entry (d+k)*(20-(d+k))) := by
      rw [base]
      cases k with
      | zero => simpa using init
      | succ k => simpa using ih (by omega)
    rw [← Nat.add_assoc,cursor,num,width]
    apply segment before
    intro j
    have h := congrFun (congrFun probes i) j
    simp only [freshPoints,freshEnd,index,width] at h
    exact h

private theorem injective : Function.Injective unpack := by
  intro x y same
  obtain ⟨a,bc⟩ := Prod.mk.inj same
  obtain ⟨b,c⟩ := Prod.mk.inj bc
  have u := advance (s := S₁) (d := 0) (fun _ => rfl)
    (by intro i; fin_cases i <;> decide +kernel) (by intro i hi; exact (Nat.not_lt_zero _ hi).elim) a
  have v := advance (s := S₂) (d := 4) (fun _ => rfl)
    (by intro i; fin_cases i <;> decide +kernel) u b
  have t := advance (s := S₃) (d := 8) (fun _ => rfl)
    (by intro i; fin_cases i <;> decide +kernel) v c
  funext i
  have h := t i.val (show i.val < cursor 13 by rw [OOD.total]; exact i.isLt)
  simpa only [stream,dite_eq_left i.isLt] using h

private def size (s : Schedule) :=
  (s.shape.depth+s.shape.m)*s.shape.anchors +
    ∑ i : Fin s.shape.depth, (i.val+s.shape.m)*s.shape.fresh i.val

private theorem card (K : Type) [Fintype K] (s : Schedule) :
    Fintype.card (Batch K s) = Fintype.card K ^ size s := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_pi]
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,← pow_add,← pow_mul,
    prod_pow_eq_pow_sum,size]

private theorem totalCard (K : Type) [Fintype K] :
    Fintype.card (Fin OOD.count → K) = Fintype.card (Blocks K) := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_prod (Batch K S₂) (Batch K S₃),
    card,card,card,← pow_add,← pow_add]
  exact congrArg (Fintype.card K ^ ·)
    (show OOD.count = size S₁ + (size S₂ + size S₃) by decide +kernel)

def layout : Crossing.Input OOD.count ≃ Blocks F :=
  Equiv.ofBijective unpack ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨injective,totalCard F⟩)

/-- The 2,696 public mask coefficients precede the point tape. The last
coordinate is the multiplier for the mask equation. -/
def assemble : Masks × F × Blocks F ≃ Draws OOD.count :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) layout.symm).trans
    (Fin.snocEquiv fun _ : Fin (OOD.count+1) => F))).trans (Fin.appendEquiv 2696 _)

variable (m : Masks) (α : F) (b : Blocks F)

theorem weights : Draws.weights (assemble (m,α,b)) = m :=
  congrArg Prod.fst (assemble.symm_apply_apply (m,α,b))

theorem alpha : Draws.alpha (assemble (m,α,b)) = α :=
  congrArg (fun x => x.2.1) (assemble.symm_apply_apply (m,α,b))

theorem blocks : unpack (Draws.ordinary (assemble (m,α,b))) = b :=
  congrArg (fun x => x.2.2) (assemble.symm_apply_apply (m,α,b))

theorem allDraws (pay : Draws OOD.count → ℝ) :
    (𝔼 z, pay z) = 𝔼 m, 𝔼 α, 𝔼 a, 𝔼 b, 𝔼 c, pay (assemble (m,α,a,b,c)) := by
  refine (Fintype.expect_equiv assemble (fun v => pay (assemble v)) pay (fun _ => rfl)).symm.trans ?_
  rw [← univ_product_univ,expect_product]
  apply expect_congr rfl
  intro _ _
  rw [← univ_product_univ,expect_product]
  apply expect_congr rfl
  intro _ _
  rw [← univ_product_univ,expect_product]
  apply expect_congr rfl
  intro _ _
  rw [← univ_product_univ,expect_product]

end Review.Fields.PointDraw
