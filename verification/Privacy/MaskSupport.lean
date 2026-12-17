import Privacy.Bijection

/-! Where can a change of masks reach after the first eight folds? -/
noncomputable section
namespace Ironwood.Privacy.RS.Offline
open Concrete DriftLab.Binary Ironwood.Commitment.Address Ironwood.Coding
open Mask (marked count even_slot odd_slot)
open scoped Classical
set_option synthInstance.maxSize 4096

private theorem prefixMarked (k i : ℕ) (hk : k < 13) (hi : i < count k) : marked k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have step : count (k+1) ≤ 2 * count k :=
      (show ∀ j : Fin 12, count (j.val+1) ≤ 2 * count j.val by decide +kernel) ⟨k,by omega⟩
    by_cases h : i%2 = 0
    · rw [show i = 2*(i/2) by omega,even_slot]
      exact ih _ (by omega) (by omega)
    · rw [show i = 2*(i/2)+1 by omega,odd_slot]
      omega

private def Within {m n : ℕ} (k : ℕ) (t : Layer m n) :=
  ∀ r i j, ¬marked k (flat i j) → t (scatter r) i j = 0

private theorem start : Within 13 Plan.start := by
  intro r i j h
  change (if _ : marked 13 (flat i j) then _ else (0 : F)) = 0
  exact dite_eq_right h

private theorem down {m n k : ℕ} {t : Layer m (n+1)}
    (h : Within (k+1) t) (hk : k < 13) (z : F) : Within k (Mask.folded z t) := by
  intro r i j off
  have left : ¬marked (k+1) (flat (Fin.cons false i) j) := by
    simpa only [pair, Bool.false_eq_true, ite_false, add_zero, even_slot] using off
  have right : ¬marked (k+1) (flat (Fin.cons true i) j) := by
    rw [pair,ite_eq_left rfl,odd_slot]
    exact fun e => off (prefixMarked k _ hk e)
  simp [Mask.folded,fold,side,h r _ _ left,h r _ _ right]

private theorem through {m b n k : ℕ} (r : Fin b → F) (d : ℕ)
    (hd : n+d ≤ b) (hk : k+d ≤ 13) {t : Layer m (n+d)} (h : Within (k+d) t) :
    Within k (reduce r n d hd t) := by
  induction d with
  | zero => exact h
  | succ d ih => exact ih (by omega) (by omega) (down (k := k+d) h hk _)

private theorem middle (p : Plan) : Within 9 p.middle := by
  intro r i j h
  exact through (n := 0) (k := 9) p.first.r 4 le_rfl le_rfl start r Fin.elim0
    (Fin.append i j) (fun e => h ((append i j) ▸ e))

private theorem last (p : Plan) : Within 5 p.last := by
  intro r i j h
  exact through (n := 0) (k := 5) p.second.r 4 le_rfl (by decide) (middle p) r Fin.elim0
    (Fin.append i j) (fun e => h ((append i j) ▸ e))

/-- Degree-ordered bases preserve every coefficient prefix. -/
def Ordered {s : Ironwood.Outer.Schedule} (c : Ironwood.Outer.RS.Code s F) : Prop :=
  ∀ (x : s.Column F) (d : ℕ), (∀ j, d < (index _ j).val → x j = 0) →
    (c.basis x).val.natDegree ≤ d

/-- Add z times selected high coefficients to the low prefix. Reading
only above that prefix gives U² = 0. The inverse works even at z = 0. -/
def shear {V : Type} [AddCommGroup V] [Module F V]
    (U : V →ₗ[F] V) (disjoint : ∀ x, U (U x) = 0) (z : F) : V ≃ₗ[F] V where
  toLinearMap := LinearMap.id + z • U
  invFun x := x - z • U x
  left_inv x := by
    change x + z • U x - z • U (x + z • U x) = x
    rw [map_add,map_smul,disjoint,smul_zero,add_zero,add_sub_cancel_right]
  right_inv x := by
    change x - z • U x + z • U (x - z • U x) = x
    rw [map_sub,map_smul,disjoint,smul_zero,sub_zero,sub_add_cancel]

/-- The existing RS decoder works with this basis, for the same points
and degree bound. The terminal encoder retains its original basis. -/
def recode {s : Ironwood.Outer.Schedule} (c : Ironwood.Outer.RS.Code s F)
    (U : s.Column F →ₗ[F] s.Column F) (disjoint : ∀ x, U (U x) = 0) (z : F) :
    Ironwood.Outer.RS.Code s F :=
  {c with basis := (shear U disjoint z).trans c.basis}

variable {s : Ironwood.Outer.Schedule}

/-- A tap sends one high coefficient into each low coefficient. -/
structure Taps (s : Ironwood.Outer.Schedule) where
  src : Fin s.queries → Fin (2^s.shape.m)
  high : ∀ j, s.queries ≤ (src j).val

namespace Taps
/-- TS02 reads the ends of nine odd mask prefixes. Leave the very
last address free for the spare. The shift undoes the intervening folds. -/
def tails (start : ℕ) (sizes : List ℕ) : List ℕ :=
  (List.range sizes.length).flatMap fun i =>
    let n := sizes[i]?.getD 0
    let stop := (Mask.counts[start+i]?.getD 0) - (if start+i = 12 then 1 else 0)
    (List.range n).map fun j => (2*(stop-n+j)+1)*2^i

private def fromList (s : Ironwood.Outer.Schedule) (a : List ℕ) (length : a.length = s.queries)
    (bounds : ∀ j ∈ a, s.queries ≤ j ∧ j < 2^s.shape.m) : Taps s where
  src i := ⟨a[i.val]'(by rw [length]; exact i.isLt), (bounds _ (List.getElem_mem _)).2⟩
  high _ := (bounds _ (List.getElem_mem _)).1

def initial := fromList S₁ (tails 4 [1,32,16,7]) (by decide +kernel) (by decide +kernel)
def middle := fromList S₂ (tails 8 [2,20,10,5,1]) (by decide +kernel) (by decide +kernel)

variable (h : Taps s)

def read : s.Column F →ₗ[F] s.Column F :=
  LinearMap.pi fun i => if e : (index _ i).val < s.queries then
    LinearMap.proj ((index _).symm (h.src ⟨_,e⟩)) else 0

theorem twice (x : s.Column F) : h.read (h.read x) = 0 := by
  funext i
  simp only [read,LinearMap.pi_apply,Pi.zero_apply]
  split
  · simp [Equiv.apply_symm_apply, Nat.not_lt.mpr (h.high _)]
  · rfl

theorem ordered {c : Ironwood.Outer.RS.Code s F} (o : Ordered c) (z : F) :
    Ordered (recode c h.read h.twice z) := by
  intro x d hx
  apply o (shear h.read h.twice z x)
  intro i hi
  change x i + z • (h.read x i) = 0
  rw [hx i hi,zero_add]
  suffices h.read x i = 0 by rw [this,smul_zero]
  simp only [read,LinearMap.pi_apply]
  split
  · rename_i e
    apply hx
    rw [Equiv.apply_symm_apply]
    exact (hi.trans e).trans_le (h.high _)
  · rfl

/-- Evaluate one column at the sampled positions. -/
def sample (c : Ironwood.Outer.RS.Code s F) (q : Fin s.queries ↪ s.Position) :
    s.Column F →ₗ[F] (Fin s.queries → F) :=
  LinearMap.pi fun i => (LinearMap.proj (q i)).comp c.encode

/-- Interpolating the sampled values removes all dependence on the
positions from the coefficient of z. The same inverse works for all
columns and every z. This is a change of equations in the proof only. -/
theorem eliminate {c : Ironwood.Outer.RS.Code s F} (o : Ordered c)
    (q : Fin s.queries ↪ s.Position) (pos : 0 < s.queries)
    (size : s.queries ≤ 2^s.shape.m) :
    ∃ inv : (Fin s.queries → F) ≃ₗ[F] (Fin s.queries → F), ∀ x z,
      inv (sample (recode c h.read h.twice z) q x) =
        inv (sample c q x) + z • (fun j => x ((index _).symm (h.src j))) := by
  let low : (Fin s.queries → F) →ₗ[F] s.Column F := LinearMap.pi fun i =>
    if e : (index _ i).val < s.queries then LinearMap.proj ⟨_,e⟩ else 0
  have deg (x) : (c.basis (low x)).val.natDegree < s.queries := by
    apply Nat.lt_of_le_of_lt (o _ (s.queries-1) ?_) (by omega)
    intro i hi
    simp only [low,LinearMap.pi_apply,dite_eq_right (show ¬(index _ i).val < s.queries by omega)]
    rfl
  let a := (sample c q).comp low
  have inj : Function.Injective a := by
    intro x y e
    have eq : low x = low y := by
      apply c.basis.injective
      apply Subtype.ext
      exact Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (c.points.injective.comp q.injective)
        (fun i => congrFun e i) (by rw [Fintype.card_fin]; exact max_lt (deg x) (deg y))
    funext i
    have eqi := congrFun eq ((index _).symm (Fin.castLE size i))
    simpa [low,i.isLt] using eqi
  let b := LinearEquiv.ofBijective a ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
  refine ⟨b.symm,fun x z => ?_⟩
  let v := fun j => x ((index _).symm (h.src j))
  have read_eq : h.read x = low v := by
    funext i
    simp only [read,low,LinearMap.pi_apply]
    split <;> rfl
  change b.symm (sample c q (x + z • h.read x)) = b.symm (sample c q x) + z • v
  rw [read_eq,map_add,map_smul,map_add,map_smul]
  exact congrArg (fun w => b.symm (sample c q x) + z • w) (b.symm_apply_apply v)

/-- On mask differences the change of basis can affect only lane zero.
This is why the other openings have no extra degree in z. -/
private theorem quiet {k : ℕ} {t : Input s} (cover : Within k t)
    (off : ∀ i : Fin (2^s.shape.depth), i.val ≠ 0 → ∀ j,
      Mask.reserved k ((h.src j).val * 2^s.shape.depth + i.val) = false)
    (r : Masks) (i : Fin (2^s.shape.depth)) (ne : i.val ≠ 0) :
    h.read (t (scatter r) ((index _).symm i)) = 0 := by
  funext j
  simp only [read,LinearMap.pi_apply,Pi.zero_apply]
  split
  · apply cover
    rw [flat,Equiv.apply_symm_apply,Equiv.apply_symm_apply,marked,off _ ne]
    decide
  · rfl

theorem initial_quiet (r : Masks) (i : Fin 16) (ne : i.val ≠ 0) :
    initial.read (Plan.start (scatter r) ((index _).symm i)) = 0 :=
  initial.quiet start (by decide +kernel) r i ne

theorem middle_quiet (p : Plan) (r : Masks) (i : Fin 16) (ne : i.val ≠ 0) :
    middle.read (p.middle (scatter r) ((index _).symm i)) = 0 :=
  middle.quiet (Offline.middle p) (by decide +kernel) r i ne

end Taps

def lane (c : Coins s) (t : Input s) (v : Ironwood.Composition.Word)
    (i : Fin (2^s.shape.depth)) : Polynomial F :=
  (c.code.basis (t v ((index _).symm i))).val

private theorem bounded {k d : ℕ} {t : Input s} {c : Coins s} (h : Within (k+1) t)
    (o : Ordered c.code) (a : Fin (2^s.shape.depth)) (odd : a.val % 2 = 1)
    (size : 2 * count k ≤ (d+1) * 2^s.shape.depth + a.val)
    (r : Masks) : (lane c t (scatter r) a).natDegree ≤ d := by
  apply o
  intro j hj
  apply h
  rw [flat,Equiv.apply_symm_apply]
  have le := Nat.add_le_add_right (Nat.mul_le_mul_right (2^s.shape.depth) hj) a.val
  have bound := size.trans le
  have even : 2 ∣ 2^s.shape.depth := by
    apply dvd_pow_self
    intro e
    have ha := a.isLt
    have u : 2^s.shape.depth = 1 := by rw [e,pow_zero]
    omega
  obtain ⟨b,hb⟩ := dvd_mul_of_dvd_right even (index _ j).val
  rw [show (index _ j).val * 2^s.shape.depth + a.val = 2*(b + a.val/2)+1 by omega,
    odd_slot]
  omega

/-- Verify the four actual mask prefixes through both changes of stage. -/
structure Bases (p : Plan) : Prop where
  one : Ordered p.first.code
  two : Ordered p.second.code
  three : Ordered p.third.code

variable {p : Plan}

theorem Bases.first (o : Bases p) (r : Masks) :
    (lane p.first Plan.start (scatter r) 1).natDegree ≤ 56 :=
  bounded start o.one 1 (by decide) (by decide +kernel) r

theorem Bases.second (o : Bases p) (r : Masks) :
    (lane p.second p.middle (scatter r) 15).natDegree ≤ 38 :=
  bounded (middle p) o.two 15 (by decide) (by decide +kernel) r

theorem Bases.left (o : Bases p) (r : Masks) :
    (lane p.third p.last (scatter r) 17).natDegree ≤ 12 :=
  bounded (last p) o.three 17 (by decide) (by decide +kernel) r

theorem Bases.right (o : Bases p) (r : Masks) :
    (lane p.third p.last (scatter r) 19).natDegree ≤ 12 :=
  bounded (last p) o.three 19 (by decide) (by decide +kernel) r

end Ironwood.Privacy.RS.Offline
