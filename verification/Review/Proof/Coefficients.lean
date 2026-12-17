import Review.Proof.Arithmetic

/-! Static wiring for polynomials. Each output coefficient of a product
is a dot product. Remainder by a fixed divisor is a linear map. -/
noncomputable section
namespace Review.Cost
open Ironwood Polynomial
open scoped Classical
variable {U : Type} {l : U → Commitment.History} {g : Bank U}
    {p q : U → Poly} {n m k d : ℕ}

theorem constPoly {a : U → F} (ha : Cost l g a n) :
    Cost l g (fun x => C (a x)) (n+1) := by
  refine (array (d := 0) (n := n) (fun x => by simp) ?_).pad (by simp)
  intro i hi
  obtain rfl := Nat.eq_zero_of_le_zero hi
  simpa using ha

theorem choosePoly {test : U → Prop} [DecidablePred test] (h : Cost l g test k)
    (a : Cost l g p n) (b : Cost l g q m) (hp : Fits d p) (hq : Fits d q) :
    Cost l g (fun x => if test x then p x else q x) (k+n+m+(d+1)) := by
  rw [add_assoc,add_assoc]
  refine h.use fun _ inc cond => ?_
  refine (a.more inc).use fun _ j left => ?_
  refine (b.more (inc.trans j)).use fun _ u right => ?_
  have size : Fits d (fun x => if test x then p x else q x) := by
    intro x
    dsimp only
    split
    · exact hp x
    · exact hq x
  rw [← Nat.mul_one (d+1)]
  refine array size fun i _ => ?_
  refine ((cond.more (j.trans u)).choose ((left.more u).coeff i) (right.coeff i) .field).rewrite ?_
  intro x
  split <;> rfl

theorem polyMul (a : Cost l g p 0) (b : Cost l g q 0) (hp : Fits d p) (hq : Fits d q) :
    Cost l g (fun x => p x * q x) ((2*d+1)^2) := by
  rw [sq]
  have size : Fits (2*d) (fun x => p x * q x) :=
    fun x => natDegree_mul_le.trans (by rw [two_mul]; exact Nat.add_le_add (hp x) (hq x))
  refine array size fun i hi => ?_
  simp only [coeff_mul]
  exact (products (Finset.antidiagonal i) (fun x j => (p x).coeff j.1)
    (fun x j => (q x).coeff j.2) (fun j => a.coeff j.1) (fun j => b.coeff j.2)).pad
      (by rw [Finset.Nat.card_antidiagonal]; omega)

theorem polyAdd (a : Cost l g p n) (b : Cost l g q m) (hp : Fits d p) (hq : Fits d q) :
    Cost l g (fun x => p x + q x) (n+m+(d+1)) := by
  rw [add_assoc]
  refine a.use fun _ inc left => ?_
  refine (b.more inc).use fun _ j right => ?_
  have size : Fits d (fun x => p x + q x) :=
    fun x => natDegree_add_le _ _ |>.trans (max_le (hp x) (hq x))
  rw [← Nat.mul_one (d+1)]
  refine array size fun i _ => ?_
  simp only [coeff_add]
  exact ((left.more j).coeff i).plus (right.coeff i)

theorem remainder (a : Cost l g p 0) (hp : Fits d p) (q : Poly) (hq : q.natDegree ≤ d) :
    Cost l g (fun x => p x % q) ((d+1)^2) := by
  let e := degreeLTEquiv F (d+1)
  let rem := modByMonicHom (q * C q.leadingCoeff⁻¹)
  let read := LinearMap.pi (fun i : Fin (d+1) => lcoeff F i)
  let M := read.comp (rem.comp ((degreeLT F (d+1)).subtype.comp e.symm.toLinearMap))
  have low (x : U) : p x ∈ degreeLT F (d+1) :=
    mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le (hp x)))
  let v := fun x => e ⟨p x,low x⟩
  have input : Cost l g v 0 := gather (n := 0) (fun i => a.coeff i) (by simp)
  have output := linear M input
  rw [Fintype.card_fin,zero_add,← sq] at output
  rw [← Nat.add_zero ((d+1)^2)]
  refine output.use fun _ _ data => ?_
  have size : Fits d (fun x => p x % q) := by
    intro x
    by_cases h : q = 0
    · simpa [h] using hp x
    · exact (natDegree_le_natDegree (degree_mod_lt _ h).le).trans hq
  refine (array (n := 0) size ?_).pad (by simp)
  intro i hi
  refine (data.atIdx ⟨i,Nat.lt_succ_of_le hi⟩).rewrite ?_
  intro x
  simp [M,v,read,rem,mod_def]

end Review.Cost
