import Review.Challenges.Mixed

/-! Fix all local coins of a randomized observer at once. Only the
visible inputs have to be finite. Neither the set of possible online
requests nor the raw histories need an enumeration. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000
open Commitment
open FiatShamir.Blake3 (Answer)

private theorem treeFinite (n : ℕ) : Finite (Tree n) := by
  induction n with
  | zero =>
    apply Finite.of_surjective Tree.leaf
    rintro ⟨d⟩
    exact ⟨d,rfl⟩
  | succ n ih =>
    apply Finite.of_surjective (fun x : Digest × Tree n × Tree n =>
      OuterProof.Tree.node x.1 x.2.1 x.2.2)
    intro x; cases x with | node a b c => exact ⟨(a,b,c),rfl⟩

abbrev RandomObserver (Y : Type) := Y → Tree 20 → Tree 18 → Tree 17 → History → ℝ

variable {Z Y : Type}

private theorem bundle {I : Type} [Finite I] {q : ℕ}
    (f : I → History → ℝ) (ok : ∀ i, Mixed q (f i)) :
    ∃ (s : Post.Space) (D : s.carrier → I → Algo Answer Bool),
      (∀ u i, Reference.maxCalls (D u i) ≤ q) ∧
      ∀ i r, f i r = 𝔼 u, (D u i).expect r fun _ yes => if yes then 1 else 0 := by
  let : Fintype I := Fintype.ofFinite _
  choose s run cap law using ok
  refine ⟨{carrier := ∀ i, (s i).carrier},fun u i => run i (u i),fun _ _ => cap _ _,?_⟩
  intro i r
  exact (law i r).trans (Tests.Bound.marginal (D := fun j => (s j).carrier) i
    (fun u => (run i u).expect r fun _ yes => if yes then 1 else 0)).symm

theorem fixObserver [Finite Z] [Finite Y] (f : Z → RandomObserver Y) {q : ℕ}
    (ok : ∀ z d a b e, Mixed q (f z d a b e)) :
    ∃ (s : Post.Space) (D : s.carrier → Z → Forest.Observe Y),
      (∀ i z, Forest.Limited q (D i z)) ∧
      ∀ z d a b e r, f z d a b e r =
        𝔼 i, (D i z d a b e).expect r fun _ yes => if yes then 1 else 0 := by
  let := treeFinite
  obtain ⟨s,D,cap,law⟩ := bundle
    (fun i : Z × Y × Tree 20 × Tree 18 × Tree 17 => f i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2)
    (fun i => ok _ _ _ _ _)
  exact ⟨s,fun u z d a b e => D u (z,d,a,b,e),fun u z d a b e => cap u (z,d,a,b,e),
    fun z d a b e => law (z,d,a,b,e)⟩

variable [AddCommGroup Y] [Module F Y] (h : History) (p : Tape Y) (x : Composition.Word)
  (f : RandomObserver Y)

def withReal :=
  (Forest.realTree p.first x LaneCodec.first).expect h fun r₁ a =>
  (Forest.realTree p.middle x LaneCodec.second).expect r₁ fun r₂ b =>
  (Forest.realTree p.last x LaneCodec.third).expect r₂ fun r₃ e =>
    f (p.view x) a b e r₃

def withSim :=
  𝔼 u : Forest.Index p → FiatShamir.Blake3.Block,
  (Forest.simTree p.first x LaneCodec.first (fun i => u (.inl i))).expect h fun r₁ a =>
  (Forest.simTree p.middle x LaneCodec.second (fun i => u (.inr (.inl i)))).expect r₁ fun r₂ b =>
  (Forest.simTree p.last x LaneCodec.third (fun i => u (.inr (.inr i)))).expect r₂ fun r₃ e =>
    f (p.view x) a b e r₃

variable {I : Type} [Fintype I] (D : I → Forest.Observe Y)
  (law : ∀ d a b e r, f d a b e r =
    𝔼 i, (D i d a b e).expect r fun _ yes => if yes then 1 else 0)

include law

theorem withReal_eq : withReal h p x f = 𝔼 i, Forest.actual h p (D i) x := by
  simp only [withReal,law,Forest.actual,Forest.real,Algo.expect_bind,OuterProof.commute]

theorem withSim_eq : withSim h p x f = 𝔼 i, Forest.ideal h p (D i) x := by
  unfold Forest.ideal
  rw [expect_comm]
  simp only [withSim,law,Forest.simulate,Algo.expect_bind,OuterProof.commute]

end Review.Fields
