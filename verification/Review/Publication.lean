import Review.RankSession

/-! For any starting history, the simulated probability of a positive
response on publication lies between zero and the publication probability.
Both use exactly the same search failures and rank check. -/
noncomputable section
namespace Review.Prefix.Rank
open DriftLab Ironwood Boundary Outer Binary Folding OuterProof Fields Finset Privacy.RS
open Privacy.RS.Concrete Commitment
open FiatShamir.Blake3 (Digest Answer)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 950000
attribute [local irreducible] full Finset.expect Batching.nonces released SearchTape.draw

local instance {n k : ℕ} : Nonempty (Weights F n k) := by
  cases n <;> simp only [Weights] <;> infer_instance

private def Part (x y : ℝ) := 0 ≤ x ∧ x ≤ y ∧ y ≤ 1

private theorem zero : Part 0 0 := ⟨le_rfl,le_rfl,zero_le_one⟩

private theorem mean {I : Type} [Fintype I] [Nonempty I] {f g : I → ℝ}
    (ok : ∀ i, Part (f i) (g i)) : Part (𝔼 i, f i) (𝔼 i, g i) :=
  ⟨expect_nonneg fun i _ => (ok i).1,expect_le_expect fun i _ => (ok i).2.1,
    expect_le univ_nonempty fun i _ => (ok i).2.2⟩

private theorem oracle {A : Type} (p : Algo Answer A) (r : History) (f g : History → A → ℝ)
    (ok : ∀ l a, Part (f l a) (g l a)) : Part (p.expect r f) (p.expect r g) := by
  induction p generalizing r with
  | done => apply ok
  | query i next ih =>
    simp only [Algo.expect]
    split
    · apply ih
    · exact mean fun y => ih y _

private theorem search {I A : Type} [Fintype A] [Nonempty A] {m : ℕ} [NeZero m]
    (ids : List I) (f g : SearchTape I m A → ℝ) (ok : ∀ t, Part (f t) (g t)) :
    Part (SearchTape.draw ids f (fun _ => 0)) (SearchTape.draw ids g (fun _ => 0)) := by
  induction ids generalizing f g with
  | nil => rw [SearchTape.draw,SearchTape.draw]; exact zero
  | cons i ids ih =>
    rw [SearchTape.draw,SearchTape.draw]
    apply mean; intro j
    split
    · apply ok
    · exact mean fun _ => ih _ _ (fun _ => ok _)

private theorem jobs {s : Schedule} (ids : List (Nonce s.shape)) (n : ℕ)
    (f g : Jobs s n → ℝ) (ok : ∀ u, Part (f u) (g u)) :
    Part (work ids n f) (work ids n g) := by
  induction n with
  | zero => apply ok
  | succ n ih =>
    rw [work,work]
    apply search
    exact fun _ => ih _ _ (fun _ => ok _)

private theorem links {s t : Schedule} [Nonempty (Query.Sample s)] (ids : List Link.Trial)
    (nonces : List (Nonce t.shape)) (x : State F s.shape 0)
    (f g : Link.Tape → Sampling s → MixTape s x → Attempts t → ℝ)
    (ok : ∀ a i j v, Part (f a i j v) (g a i j v)) :
    Part (linkWork ids nonces x f) (linkWork ids nonces x g) := by
  unfold linkWork
  split
  · apply mean; intro a
    apply search; intro i
    apply search; intro j
    exact jobs _ _ _ _ (ok a i j)
  exact zero

private def response (g : Algo Online.Oracle Bool) (l : Online.Log) (r : History) :=
  𝔼 u : (Post.coins g).carrier, (Post.run g u l).expect r fun _ y => if y then 1 else 0

private theorem observe (after : Follow) (d : Digest) (α : F) (p : Reference.Proof)
    (l : Online.Log) (r : History) :
    Part (response (publish (only after) α d (some p)) l r)
      (response (publish (only (fun _ _ => .done true)) α d (some p)) l r) := by
  have stop : response (.done false) l r = 0 := by simp [response,Post.run,Algo.expect]
  unfold publish
  split
  swap; · simpa only [stop] using zero
  unfold only
  cases release (some p) with
  | none => simpa only [Option.elim_none,stop] using zero
  | some a =>
    simp only [Option.elim_some]
    rw [show response (.done true) l r = 1 from by simp [response,Post.run,Algo.expect]]
    unfold response
    rw [← Fintype.expect_const (ι := (Post.coins (after d (some a))).carrier) (1:ℝ)]
    apply mean
    intro u
    have one (q : Algo Answer Bool) (h : History) :
        Part (q.expect h fun _ b => if b then 1 else 0) 1 := by
      induction q generalizing h with
      | done b => cases b <;> simp [Part,Algo.expect]
      | query i next ih =>
        rw [Algo.expect]
        split
        · apply ih
        rw [← Fintype.expect_const (ι := Answer i) (1:ℝ)]
        apply mean
        intro a
        simpa only [Fintype.expect_const] using ih a _
    simpa only [Fintype.expect_const] using one (Post.run (after d (some a)) u l) r

private theorem pathPart (x : Security.Public) (d : Digest) (h : Online.Log)
    (I : Composition.Circuit) (L : Composition.Layout) (s : Path) (t : Batching.Tape)
    (after : Follow) (parent : Privacy.Trees.Parent) :
    Part (pathSim x d h I L s t (only after) parent)
      (pathSim x d h I L s t (only (fun _ _ => .done true)) parent) := by
  unfold pathSim simulated withSim
  iterate 5 apply mean; intro _
  apply oracle; intro r₁ a
  apply oracle; intro r₂ b
  apply oracle; intro r₃ c
  unfold watchPath watch publicWork
  dsimp only
  apply jobs; intro u
  apply links; intro aux i f v
  apply links; intro aux' j g r
  unfold endWork
  split
  swap; · exact zero
  apply mean; intro aux''
  apply search; intro k
  exact observe _ _ _ _ _ _

private theorem samplePart (I : Composition.Circuit) (f g : Path → Batching.Tape → ℝ)
    (ok : ∀ s t, Part (f s t) (g s t)) : Part (sample I f) (sample I g) := by
  have aux {Q A : Type} {O : Q → Type} [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]
      (q : Algo O A) (u v : Log O → A → ℝ) (le : ∀ l a, Part (u l a) (v l a)) :
      Part (logged q u) (logged q v) := by
    induction q generalizing u v with
    | done => apply le
    | query i next ih =>
      rw [logged,logged]
      apply mean; intro a
      apply ih; exact fun l x => le _ x
  unfold sample
  apply mean; intro y
  unfold released
  apply aux
  rintro l (_|r)
  · exact zero
  rw [Option.elim_some,Option.elim_some]
  apply mean; intro u
  split
  · apply mean; intro ad
    apply search
    apply ok
  · exact zero

variable (x : Security.Public) (p : Placement.Checked) (after : Follow)
  {C : R1CS.ChipCircuit} (dims : Dimensions C) (h : Online.Log) (parent : Privacy.Trees.Parent)

private theorem publication (d : Digest) :
    Part (published x p d after dims h parent) (mass x p d dims h parent) := by
  unfold mass published
  apply samplePart
  intro s t
  apply pathPart

theorem probability (d : Digest) : mass x p d dims h parent ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨lo,_,hi⟩ := publication x p (fun _ _ => .done true) dims h parent d
  exact ⟨lo,hi⟩

theorem normalized : simulate x p after dims h parent ∈ Set.Icc (0:ℝ) 1 := by
  have point (d : Digest) :
      published x p d after dims h parent + (1 - mass x p d dims h parent) * yes h (after d none)
        ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨lo,le,hi⟩ := publication x p after dims h parent d
    have ok : yes h (after d none) ∈ Set.Icc (0:ℝ) 1 :=
      (boundedDraws _ _ _ (by intro _ b; cases b <;> simp)).1
    refine ⟨add_nonneg lo (mul_nonneg (sub_nonneg.mpr hi) ok.1),?_⟩
    exact (add_le_add le (mul_le_of_le_one_right (sub_nonneg.mpr hi) ok.2)).trans (by linarith)
  exact ⟨expect_nonneg fun d _ => (point d).1,expect_le univ_nonempty fun d _ => (point d).2⟩

end Review.Prefix.Rank
