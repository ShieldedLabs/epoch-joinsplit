import Privacy.Coverage
import Privacy.Backwards

/-!
# Conditional outer privacy

Certificate lists the facts still needed for the Recovery sender.
Lean derives the rank bound from the public query pattern, the
running claim and the readings of each fold. The prover never
constructs the OOD and sumcheck rank matrices.
-/
noncomputable section
namespace Ironwood.Privacy.RS.Query
open Drift.Core Concrete Offline Polynomial
open Ironwood.Composition (Word)
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n : ℕ} {s : Ironwood.Outer.Schedule}

structure Certificate (base : Crossing.Input n → Plan) (release : Draws n → Bool) (c : Claim) where
  encoders : ∀ z, release z = true → Encoders (prepare base z)
  pattern : Pattern
  closed : pattern.Closed
  covered : ∀ z, release z = true → pattern.CoveredLinks (prepare base z)
  alpha : ∀ z, release z = true → Draws.alpha z ≠ 0
  equations : ∀ z, release z = true → Equations (prepare base z) c
  fold : ∀ i : Fin 13, Block n i
  shape : ∀ i, (fold i).positions.carried = pattern.carried i
  sources : ∀ z, release z = true → ∀ i, (fold i).Sources (prepare base z) z
  localZero : ∀ z, release z = true → LocalZero pattern.keep fold (prepare base z)

theorem Certificate.solve {base : Crossing.Input n → Plan} {release : Draws n → Bool}
    {c : Claim} (cert : Certificate base release c)
    (free : ∀ r, c.form (scatter r) = 0) (z) (pass : release z = true)
    (good : ∀ i, ¬(cert.fold i).bad ((cert.fold i).inputs (prepare base) z)) :
    Function.Surjective (output (prepare base z) cert.pattern.keep) := by
  apply (cert.localZero z pass).solve (cert.sources z pass) cert.closed cert.shape free
    (cert.equations z pass) (cert.pattern.links (cert.covered z pass))
  intro i
  rw [Block.actual_eq _ _ (cert.alpha z pass) (cert.equations z pass)]
  exact good i

/-!
## Matching inherited readings to src/outer/query.rs

At a stage boundary, Covered means the new openings determine an old
evaluation. The sender recognizes full bands [h,2h) for powers of two h
and treats zero separately. To justify skipping those readings, show
the high basis coordinates are fixed throughout the band and interpolate
the h remaining basis elements from the h openings.

At fixed exit E = (1+r)U + rV, an inherited reading U + sV has
coefficient s + r/(1+r) on V. The subfield check excludes zero.
Paired addresses differing in the current bit specify one reading
on V and one on E. Carry the latter and reject any final carry.
LocalZero must identify the resulting readings with the odd prefix.

For PositionTest let G vanish at the new openings, w be the stage
width and L_x send new basis element j to old element w·j at x.
The test in independent eliminates the functionals

    ∑ k, L_x(G Y^k) P_k(X(x)),    deg P_k < number of free lanes.

Here X is the next normalized coordinate and k runs over the spare
low degrees. For weights v at x choose a nonzero pivot p of greatest
remaining dimension. Replace e_p by (X+X(x))e_p and each other e_k
by v_p e_k + v_k e_p. These span the kernel of the reading within
the new degree limits. The Rust updates evaluate them at later points.
-/

/-- Share three leading coefficients across all stages and clear the higher ones. -/
private def tail (a : Secret) (k : ℕ) (j : Fin 3) (i : Fin k) :=
  if i.val = 0 then a j else 0

private theorem moves {view : Word →ₗ[F] View} {stage : Stage view s.logN s.shape.depth}
    (c : Coins s) (t : Input s) (L : Fin 3 → Fin (2^s.shape.depth))
    {k : ℕ} (hk : 0 < k)
    (enc : stage.encode = leaves c.code t)
    (opened : ∀ j, stage.opened ((addr _).symm (c.sample j)))
    (v : Secret → Word) (fixed : ∀ a, view (v a) = 0)
    (bound : ∀ a j, (lane c t (v a) (L j)).natDegree < s.queries + k)
    (spec : ∀ a, (fun j (i : Fin k) => (lane c t (v a) (L j)).coeff (s.queries + i.val)) =
      tail a k) : stage.Moves v := by
  intro i hidden a b same
  change stage.encode (v a) i = stage.encode (v b) i at same
  funext j
  let f := fun x => lane c t (v x) (L j)
  have coeff (x) (i : Fin k) : (f x).coeff (s.queries + i.val) = if i.val = 0 then x j else 0 :=
    congrFun (congrFun (spec x) j) i
  have deg (x) : (f x).natDegree ≤ s.queries := by
    by_contra! lt
    have e := coeff x ⟨(f x).natDegree-s.queries,by have := bound x j; unfold f at *; omega⟩
    simp only [Nat.add_sub_of_le lt.le, ite_eq_right (show (f x).natDegree-s.queries ≠ 0 by omega)] at e
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt lt) e
  -- The opened positions plus i give one more evaluation than the degree.
  let atLeaf := fun q => (addr _).symm (c.sample q)
  let site : Option (Fin s.queries) → BitPath s.logN := fun q => q.elim i atLeaf
  have distinct : Function.Injective site := by
    have ne (q) : atLeaf q ≠ i := fun e => hidden (e ▸ opened q)
    have inj : Function.Injective atLeaf := (addr _).symm.injective.comp c.sample.injective
    rintro (_|q) (_|r) e
    · rfl
    · exact (ne r e.symm).elim
    · exact (ne q e).elim
    · exact congrArg some (inj e)
  have zero : f a = f b := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _
      (c.code.points.injective.comp ((addr _).injective.comp distinct))
    · intro q
      have e : stage.encode (v a) (site q) = stage.encode (v b) (site q) := by
        cases q with
        | none => exact same
        | some q =>
          exact (stage.disclosed _ (fixed a) _ (opened q)).trans
            (stage.disclosed _ (fixed b) _ (opened q)).symm
      rw [enc] at e
      exact congrFun e ((Ironwood.Coding.index _).symm (L j))
    · simpa using Nat.lt_succ_of_le (max_le (deg a) (deg b))
  have head (x) : (f x).coeff s.queries = x j := by simpa [f] using coeff x ⟨0,hk⟩
  rw [← head a,← head b,zero]

/-- Use the same solver twice. Match the observed fields with zero tails
to hide the witness. Then vary the tails with zero observed fields to
hide the unopened leaves. -/
theorem sufficient {p : Plan} {c : Claim} (shape : Bases p)
    (free : ∀ r, c.form (scatter r) = 0) (eqs : Equations p c)
    {keep : Finset Index} (links : Links p keep)
    (solve : Function.Surjective (output p keep)) : p.Private c := by
  constructor
  · intro delta valid
    obtain ⟨u,h⟩ := solve (kept p keep delta,0,0,0)
    have hu : kept p keep (scatter u) = kept p keep delta := congrArg Prod.fst h
    have hv := eqs.replay links (delta - scatter u)
      (by rw [map_sub,valid,free,sub_zero]) (by rw [map_sub,hu,sub_self])
    rw [map_sub,sub_eq_zero] at hv
    exact ⟨u,hv.symm⟩
  · choose u spec using fun a => solve (0,tail a 9,tail a 27,tail a 6)
    let v := scatter ∘ u
    have fixed (a) : p.view (v a) = 0 :=
      eqs.replay links (scatter (u a)) (free _) (congrArg Prod.fst (spec a))
    refine ⟨u,fixed,?_,?_,?_⟩
    · exact moves (s := S₁) (view := p.view) (stage := p.tape.first) p.first Plan.start smallLane (k := 9) (by decide) rfl
        (fun j => ⟨j,rfl⟩) v fixed (fun a => shape.first (u a)) (fun a => congrArg (fun y => y.2.1) (spec a))
    · exact moves (s := S₂) (view := p.view) (stage := p.tape.middle) p.second p.middle smallLane (k := 27) (by decide) rfl
        (fun j => ⟨j,rfl⟩) v fixed (fun a => shape.second (u a)) (fun a => congrArg (fun y => y.2.2.1) (spec a))
    · exact moves (s := S₃) (view := p.view) (stage := p.tape.last) p.third p.last largeLane (k := 6) (by decide) rfl
        (fun j => ⟨j,rfl⟩) v fixed (fun a => shape.third (u a)) (fun a => congrArg (fun y => y.2.2.2) (spec a))

variable {base : Crossing.Input n → Plan} {release : Draws n → Bool} {c : Claim}

theorem Certificate.exception (cert : Certificate base release c)
    (free : ∀ r, c.form (scatter r) = 0) :
    (Draw.uniform (Draws n)).prob (fun z => release z = true ∧ ¬(prepare base z).Private c) ≤
      13 * ((2:ℝ)^19 / 2^256) := by
  let d := Draw.uniform (Draws n)
  let fails := fun i z => (cert.fold i).bad ((cert.fold i).inputs (prepare base) z)
  have one (i) : d.prob (fails i) ≤ (2:ℝ)^19 / 2^256 :=
    (cert.fold i).failure (prepare base)
  refine le_trans (d.prob_mono ?_) (by simpa using Crossing.unionBound d fails one)
  rintro z _ ⟨pass,h⟩
  by_contra! no
  exact h (sufficient (cert.encoders z pass).ordered free (cert.equations z pass)
    (cert.pattern.links (cert.covered z pass)) (cert.solve free z pass no))

def error (a b : ℕ) : ℝ := ((a:ℝ) + b) / 2^384 + 13 * ((2:ℝ)^19 / 2^256)

theorem budget {a b : ℕ} (cap : a + b ≤ 2^128) : error a b < 1 / (2:ℝ)^233 := by
  have bound : (a:ℝ) + b ≤ 2^128 := by exact_mod_cast cap
  exact lt_of_le_of_lt (add_le_add (div_le_div_of_nonneg_right bound (by positivity))
    (le_refl (13 * ((2:ℝ)^19 / 2^256)))) (by
      rw [show (384:ℕ) = 256 + 128 by decide, pow_add]
      norm_num)

/-- Compare publication and refusal in the two experiments. The observer
sees the entire field tape. The simulator takes just the public claim. -/
theorem privacy (cert : Certificate base release c) (abort : ℝ)
    (x : Word) (valid : ∀ m, c.form (x + scatter m) = c.target)
    (l : Log (Trees.Oracle F)) (D : Draws n → View → Trees.Observer F)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ z y, Trees.Limited b (D z y)) :
    let draws := Draw.uniform (Draws n)
    let tape := fun z => (prepare base z).tape
    |draws.mean (fun z => if release z then (tape z).real l (D z) x else abort) -
     draws.mean (fun z => if release z then (tape z).simulateFrom l (D z) c.dummy else abort)| ≤
      error a b := by
  have clear : c.form x = c.target := by simpa using valid 0
  have free (r) : c.form (scatter r) = 0 := by
    have h := valid r
    rw [map_add,clear] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  exact (Plan.advantage _ (prepare base) release abort x clear l D prior cap).trans
    (add_le_add (le_refl _) (cert.exception free))

/-- The concrete target for one attempt at a certified query pattern. -/
theorem outerPrivacy (cert : Certificate base release c) (abort : ℝ)
    (x : Word) (valid : ∀ m, c.form (x + scatter m) = c.target)
    (l : Log (Trees.Oracle F)) (D : Draws n → View → Trees.Observer F)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ z y, Trees.Limited b (D z y))
    (queries : a + b ≤ 2^128) :
    let draws := Draw.uniform (Draws n)
    let tape := fun z => (prepare base z).tape
    |draws.mean (fun z => if release z then (tape z).real l (D z) x else abort) -
     draws.mean (fun z => if release z then (tape z).simulateFrom l (D z) c.dummy else abort)| <
      1 / (2:ℝ)^233 :=
  (privacy cert abort x valid l D prior cap).trans_lt (budget queries)

end Ironwood.Privacy.RS.Query
