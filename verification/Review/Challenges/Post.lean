import Review.Challenges.SharedHistory

/-! An adaptive online observer can be run on the shared compression
oracle alone. Give it private coins for fresh structured questions,
honour every earlier answer, and record each new one. The observer's
finite decision tree suffices even if its space of possible keys is infinite. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000
open Outer.Family Commitment Reference

namespace Post
variable {A : Type}

structure Space where
  carrier : Type
  [finite : Fintype carrier]
  [inhabited : Nonempty carrier]

attribute [instance] Space.finite Space.inhabited

def coins : Algo Online.Oracle A → Space
  | .done _ => {carrier := Unit}
  | .query k f => {carrier := Online.Oracle k × (∀ y, (coins (f y)).carrier)}

private def ask (l : Online.Log) (c : Online.Context) (k : Online.Input c)
    (fallback : Online.Reply c k)
    (next : Online.Reply c k → Online.Log → Algo (Online.Reply .raw) A) :
    Algo (Online.Reply .raw) A :=
  if eq : c = .raw then by
    subst c
    exact .query k (fun y => next y l)
  else
    match l.lookup ⟨c,k⟩ with
    | some y => next y l
    | none => next fallback (l ++ [⟨⟨c,k⟩,fallback⟩])

def run : (p : Algo Online.Oracle A) → (coins p).carrier → Online.Log → Algo (Online.Reply .raw) A
  | .done a, _, _ => .done a
  | .query k f, u, l => ask l k.1 k.2 u.1 fun y => run (f y) (u.2 y)

theorem budget (p : Algo Online.Oracle A) (u : (coins p).carrier) (l : Online.Log) :
    maxCalls (run p u l) ≤ maxCalls p := by
  induction p generalizing l with
  | done => exact le_rfl
  | query k f ih =>
    rcases k with ⟨c,k⟩
    have step (y) (h) :
        maxCalls (run (f y) (u.2 y) h) ≤ univ.sup (fun y => maxCalls (f y)) :=
      (ih y (u.2 y) h).trans (le_sup (f := fun y => maxCalls (f y)) (mem_univ y))
    rw [run,maxCalls]
    by_cases eq : c = .raw
    · subst c
      simp only [ask]
      exact Nat.add_le_add_left (Finset.sup_le fun y _ => step y l) _
    · simp only [ask,dite_eq_right eq]
      split <;> exact (step _ _).trans (Nat.le_add_left _ _)

/-- A uniform family of continuation tapes has a uniform tape at the
branch chosen by the current answer. -/
theorem marginal {I : Type} [Fintype I] {B : I → Type} [∀ i, Fintype (B i)]
    [∀ i, Nonempty (B i)] (i : I) (g : B i → ℝ) :
    (𝔼 t : ∀ i, B i, g (t i)) = 𝔼 y, g y := by
  let swap := fun p : (∀ i, B i) × B i => (Function.update p.1 i p.2,p.1 i)
  have inv : Function.Involutive swap := by intro p; simp [swap]
  have eq := Fintype.expect_equiv (⟨swap,swap,inv,inv⟩ : Equiv.Perm ((∀ i, B i) × B i))
    (fun p => g (p.1 i)) (fun p => g p.2) (fun _ => rfl)
  rw [← univ_product_univ,expect_product,expect_product] at eq
  simpa only [Fintype.expect_const] using eq

theorem law (p : Algo Online.Oracle A) {h l : Online.Log} {r : History}
    (ok : SplitLog h l r) (pay : A → ℝ) :
    p.expect h (fun _ a => pay a) =
      𝔼 u : (coins p).carrier, (run p u l).expect r (fun _ a => pay a) := by
  induction p generalizing h l r with
  | done a => simp only [run,Algo.expect,Fintype.expect_const]
  | query k f ih =>
    rcases k with ⟨c,k⟩
    rw [Algo.expect]
    change _ = 𝔼 u : Online.Reply c k × (∀ y, (coins (f y)).carrier),
      (ask l c k u.1 (fun y => run (f y) (u.2 y))).expect r (fun _ a => pay a)
    conv_rhs => rw [← univ_product_univ,expect_product]
    by_cases eq : c = .raw
    · subst c
      have hit : h.lookup ⟨.raw,k⟩ = r.lookup k := by
        rw [← ok.raw]
        exact (Family.lookup h .raw k).symm
      rw [hit]
      have rawAsk (x : Online.Reply .raw k) (next : Online.Reply .raw k → Online.Log → Algo (Online.Reply .raw) A) :
          ask l .raw k x next = .query k (fun y => next y l) := by simp [ask]
      simp only [rawAsk,Algo.expect,Fintype.expect_const]
      cases r.lookup k with
      | some y =>
        dsimp only
        rw [ih y ok]
        exact (marginal (B := fun i => (coins (f i)).carrier) y
          (fun u => (run (f y) u l).expect r fun _ a => pay a)).symm
      | none =>
        dsimp only
        conv_rhs => rw [expect_comm]
        apply expect_congr rfl
        intro y _
        rw [ih y (ok.query k y)]
        exact (marginal (B := fun i => (coins (f i)).carrier) y
          (fun u => (run (f y) u l).expect (r ++ [⟨k,y⟩]) fun _ a => pay a)).symm
    · have hit : h.lookup ⟨c,k⟩ = l.lookup ⟨c,k⟩ := by
        rw [← Family.lookup,← Family.lookup l,ok.other c eq]
      rw [hit]
      simp only [ask,dite_eq_right eq]
      cases l.lookup ⟨c,k⟩ with
      | some y =>
        simp only [Fintype.expect_const]
        rw [ih y ok]
        exact (marginal (B := fun i => (coins (f i)).carrier) y
          (fun u => (run (f y) u l).expect r fun _ a => pay a)).symm
      | none =>
        apply expect_congr rfl
        intro y _
        erw [ih y (ok.structured c eq [⟨k,y⟩])]
        exact (marginal (B := fun i => (coins (f i)).carrier) y
          (fun u => (run (f y) u (l ++ [⟨⟨c,k⟩,y⟩])).expect r fun _ a => pay a)).symm

end Post
end Review.Fields
