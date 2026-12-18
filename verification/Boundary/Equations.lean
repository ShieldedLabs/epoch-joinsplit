import Ironwood.Online.Setup

/-! Public equations at a link. Evaluate the normalized additive basis
directly. The only operation needed on the layout is to undo the split. -/
noncomputable section
namespace Ironwood.Boundary
open Drift Binary Folding Outer Inner
open scoped Classical
set_option maxHeartbeats 600000

def point (i : ℕ) := gf64Hom (gf64FromU64 (UInt64.ofNat i))

def basisFactor (n : ℕ) (z : GF128) :=
  -- This factor vanishes at the first 2^n points and equals one at the next.
  let vanish := fun x => ∏ i : Fin (2^n), (x - point i)
  vanish z / vanish (point (2^n))

def encode {m : ℕ} (t : Cube m GF128) (i : ℕ) :=
  -- For index 5 (binary 101), multiply factors 0 and 2.
  ∑ b, t b * ∏ j, if b j then basisFactor j.val (point i) else 1

def unsplit (n m : ℕ) (t : Table GF128 m n) : Table GF128 (n+m) 0 :=
  fun _ p => t (fun i => p (Fin.castAdd m i)) (fun k => p (Fin.natAdd n k))

variable {s : Schedule} {b : Shape}

/-- The running equation has weight one. Mix the anchors, fresh points
and authenticated code symbols with the three parts of the weight vector. -/
def carry (code : Cube s.shape.m GF128 → s.Position → GF128)
    (join : Table GF128 b.m b.depth → Table GF128 s.shape.m 0)
    (x : State GF128 s.shape 0) (pos : Fin s.queries ↪ s.Position)
    (values : Fin s.queries → GF128) (w : Link.Index x s.queries → GF128) :
    Binary.Sum GF128 b.m b.depth :=
  let lhs t :=
    -- Read the new table as a single column in the previous stage.
    let v := join t
    -- The three cases are anchors, fresh probes and opened code symbols.
    let extra := Sum.elim (fun i => eval (x.anchors i).point v)
      (Sum.elim (fun i => eval (x.fresh i).point v) (fun i => code (v Fin.elim0) (pos i)))
    (∑ i, ∑ j, x.ordinary.linear i j * v i j) + ∑ i, w i * extra i
  -- Use the same weights on the claimed values and the computed evaluations.
  let rhs := Sum.elim (fun i => (x.anchors i).value) (Sum.elim (fun i => (x.fresh i).value) values)
  ⟨0,fun i j => lhs (Equation.basisVector i j),x.ordinary.target + ∑ i, w i * rhs i⟩

section Proofs
open Polynomial
theorem encode_eq (fits : s.shape.m ≤ s.logN) (small : s.logN ≤ 64)
    (t : Cube s.shape.m GF128) (i : s.Position) :
    encode t i.val = (RS.Additive.code (s := s) (RS.domain s small) fits).encode t i := by
  let x := RS.domain s small
  have domain (k : s.Position) : x k = point k.val := by
    let j := Fin.castLE (Nat.pow_le_pow_right (by decide : 0 < 2) small) k
    have h : UInt64.ofFin j = UInt64.ofNat k.val := by
      rw [← UInt64.ofNat_toNat (x := UInt64.ofFin j), UInt64.toNat_ofFin]
      rfl
    exact congrArg (fun n => gf64Hom (gf64FromU64 n)) h
  change _ = (∑ b, t b • RS.Additive.element x fits b).eval (x i)
  rw [encode,eval_finsetSum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eval_smul,smul_eq_mul,RS.Additive.element,eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  split
  · rw [RS.Additive.factor,eval_mul,eval_C,RS.Additive.scale,RS.Additive.vanish,
      eval_prod,eval_prod,basisFactor,div_eq_mul_inv,mul_comm]
    simp only [eval_sub,eval_X,eval_C,domain]
  · rw [eval_one]

theorem carry_eq (code : s.Encoder GF128)
    (layout : Table GF128 s.shape.m 0 ≃ₗ[GF128] Table GF128 b.m b.depth)
    (x : State GF128 s.shape 0) (pos : Fin s.queries ↪ s.Position)
    (values : Fin s.queries → GF128) (w : Link.Index x s.queries → GF128) :
    carry (s := s) (b := b) code layout.symm x pos values w =
      ((Link.batchAt (b := b) code layout x pos values).mix w).claim := by
  simp only [carry,Link.batchAt,Batch.mix,Equation.claim,LinearMap.add_apply,
    LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  congr 1
  · funext i j
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases k with a|a|a <;> rfl
  · congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases k with a|a|a <;> rfl
end Proofs

section TerminalSolve
open Terminal
variable (z : Exit GF128) (v : Tail GF128)

/-- Keep the 96 transmitted coordinates fixed. The remaining 32 must
have exactly one solution to all the anchor and fresh evaluations. -/
def solve : Option (Column GF128) :=
  -- Append the 96 sent values v to a candidate prefix u of length 32.
  let fits u := (∀ i, (z.anchors i).holds (join u v)) ∧ ∀ i, (z.fresh i).holds (join u v)
  if h : z.count = 5 ∧ ∃! u, fits u then some (join h.2.exists.choose v) else none

private theorem head_add (a b : Head GF128) :
    applyHead z (a+b) = applyHead z a + applyHead z b := by
  have linear : join (a+b) 0 = join a 0 + join b 0 := by
    funext _ i
    change Fin.append (a+b) (0 : Tail GF128) _ =
      Fin.append a (0 : Tail GF128) _ + Fin.append b (0 : Tail GF128) _
    generalize Drift.Coding.index 7 i = k
    cases k using Fin.addCases (m := 32) (n := 96) <;> simp
  funext i
  simp only [Pi.add_apply,applyHead,linear]
  exact map_add (Equation.dot (weight (pending z i).point)) _ _

theorem solve_eq : solve z v = reconstruct z v := by
  let fits (u : Head GF128) :=
    (∀ i, (z.anchors i).holds (join u v)) ∧ ∀ i, (z.fresh i).holds (join u v)
  have eq (u) : applyHead z u = residual z v ↔ fits u := by
    rw [system]
    exact ⟨fun f => ⟨fun i => f (.inl i),fun i => f (.inr i)⟩,fun f => Sum.rec f.1 f.2⟩
  simp only [solve]
  split
  · rename_i ok
    obtain ⟨u,hu,unique⟩ := ok.2
    have inj : Function.Injective (applyHead z) := by
      intro a b e
      have same := (eq (u+a-b)).mp (by
        rw [sub_eq_add_neg,head_add,head_add,e,add_assoc,← head_add,add_neg_cancel,← head_add,add_zero]
        exact (eq _).mpr hu)
      exact add_left_cancel (a := u) ((sub_eq_iff_eq_add.mp (unique _ same)))
    have size : Fintype.card (Fin 32) = Fintype.card (Index z) := by
      unfold Index
      rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,ok.1]
      rfl
    have bij := (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨inj,Fintype.card_congr ((Fintype.equivOfCardEq size).arrowCongr (Equiv.refl GF128))⟩
    symm
    rw [reconstruct_iff,split_join]
    exact ⟨⟨ok.1,bij⟩,rfl,ok.2.exists.choose_spec⟩
  · rename_i fail
    symm
    rw [reject]
    intro good
    obtain ⟨u,h⟩ := good.2.surjective (residual z v)
    exact fail ⟨good.1,u,(eq _).mp h,fun a ha => good.2.injective (((eq a).mpr ha).trans h.symm)⟩

end TerminalSolve
end Ironwood.Boundary
