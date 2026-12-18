import Privacy.Coverage
import Privacy.Backwards

/-!
# A local rank test for each fold

Fix the positions. Each of the thirteen small linear systems has its own
uniform inputs. The systems can share randomness. The prover never
constructs these matrices. See Certificate for the precise algebra the
reviewer must supply, and the argument below it for this schedule.
-/
noncomputable section
namespace Ironwood.Privacy.RS.Query
open Drift.Core Concrete Offline Polynomial
open Ironwood.Composition (Word)
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n : ℕ} {s : Ironwood.Outer.Schedule}

/-- Set three leading coefficients and clear the higher coefficients.
The ordinary openings determine the remaining coefficients. -/
def Reserve (c : Coins s) (t : Input s) (L : Fin 3 → Fin (2^s.shape.depth))
    (k : ℕ) (v : Word) (a : Secret) :=
  ∀ j (i : Fin k), (lane c t v (L j)).coeff (s.queries + i.val) =
    if i.val = 0 then a j else 0

/-- Solve for the retained field coordinates and one shared triple.
No prescription of the mask announcement is needed. -/
def Fill (p : Plan) (keep : Finset Index) :=
  ∀ (y : ↥keep → F) (a : Secret), ∃ r : Masks,
    kept p keep (scatter r) = y ∧
    Reserve p.first Plan.start smallLane 9 (scatter r) a ∧
    Reserve p.second p.middle smallLane 27 (scatter r) a ∧
    Reserve p.third p.last largeLane 6 (scatter r) a

structure Certificate (base : Crossing.Input n → Plan) (release : Draws n → Bool) (c : Claim) where
  encoders : ∀ z, Encoders (prepare base z)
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
    {c : Claim} (cert : Certificate base release c) (z) (pass : release z = true)
    (good : ∀ i, ¬(cert.fold i).bad ((cert.fold i).inputs (prepare base) z)) : Fill (prepare base z) cert.pattern.keep := by
  intro y a
  have invisible := cert.localZero z pass
  let tail := fun (k : ℕ) (j : Fin 3) (i : Fin k) => if i.val = 0 then a j else 0
  have rank (i) : ¬∀ cols, (((cert.fold i).actual (prepare base z) z).submatrix id cols).det = 0 := by
    rw [Block.actual_eq _ _ (cert.alpha z pass) (cert.equations z pass)]
    exact good i
  obtain ⟨m,h⟩ := invisible.solve (cert.sources z pass) cert.closed cert.shape (cert.equations z pass)
    (cert.pattern.links (cert.covered z pass)) rank
    (y,tail 9,tail 27,tail 6)
  obtain ⟨wire,rest⟩ := Prod.mk.inj h
  obtain ⟨one,rest⟩ := Prod.mk.inj rest
  obtain ⟨two,three⟩ := Prod.mk.inj rest
  exact ⟨m,wire,fun j i => congrFun (congrFun one j) i,
    fun j i => congrFun (congrFun two j) i,fun j i => congrFun (congrFun three j) i⟩

/-!
## Human review · constructing the thirteen blocks

Check the inherited readings, position test, draw labels and LocalZero against the sender. Lean constructs
the local matrices and proves the required minors and probability bound.
No rank or nonvanishing assumption is needed for the OOD or sumcheck forms.

### What does Pattern.count compare?

Repack the wire and the three high tails per stage into fold coordinates.
The direct part has 1,751 nonzero lanes (15·56 + 15·38 + 31·11),
94 inherited readings (56 + 38), 126 high coefficients (3·(9+27+6))
and 128 terminal entries. The remaining 274 forms are the two sumcheck
values per fold, anchor slopes, fresh differences and incoming projections.
Before filtering, 2,099 + 274 = 2,247 + 126. Omitting k inherited
readings subtracts k from both the direct count and the wire count.
Carry.step counts one representative for each distinct suffix and one
carry for each pair. Pattern.count sums this identity up to the last
fold, where the sender requires the carry set to be empty.
LocalZero.solve chooses a prefix for each local target. Suppose two choices
give the same output. Replay forces equal terminal words. At the last
fold where the targets differ, later choices cancel and earlier changes
have vanished. Only a fixed-exit change remains. LocalZero asks that
its direct readings vanish. Block.probe_zero handles OOD readings,
and replay already forces both sumcheck messages to vanish. This contradicts a difference in the targets. Counting now
gives surjectivity.

### Solve from the exit backwards

The 32 terminal projections and 96 transmitted coordinates determine
the terminal word on release. All 128 terminal entries are marked.
At each reverse step E is supported on the next active set, exactly
the current even support. E carries the paired readings and projected
fresh and anchor values already solved. With endpoints U,V we have

    U = (E + r V)/(1+r).

The odd prefix of V has m free coefficients. Every corresponding even
slot is marked, so U can compensate. For t opened positions each lane
of V must interpolate t values. Those values are already specified by
the nonzero lanes on the wire, folded within the stage so far. The
omitted lane zero is fixed by the stage exit evaluations inherited by
the next stage, or by the terminal word. The first fold in each stage
sets aside the last three odd lanes for Reserve. Each has exactly t+k
slots. Offline.interpolate proves the openings and the high k monomial
coefficients identify that prefix uniquely. Block.onto adds inherited
readings using Fold.PositionTest. Fold.finish sets the terminal word
first. Fold.change then lifts each change through earlier folds using
only their even slots, dividing by 1+r each time. Fold.terminal_finish
and Fold.terminal_change verify the result at the terminal word.
Fold.later proves that later fold inputs stay fixed. Check the local
readings in LocalZero.

### Carrying inherited RS readings · src/outer/query.rs

For each stage boundary keep every wire coordinate except the folded
readings at addresses x for which covered(x / w, ys) holds. Here w
is the width of the new stage and ys lists its openings. Check Covered
on the split column, independently of the four previous fold coins.
Equations.replay proves that the folded link reads exactly this column.
At zero only the constant basis element contributes.
On [h,2h) for h a power of two, the highest active basis coordinate
is one and higher coordinates vanish. The h new openings span the
readings in this band by interpolation on the h low basis elements.
The tests compare the actual old and new functionals at both boundaries.

At fold i (zero based), an old address x uses the old normalized
coordinate s_i(x) on V and weight 1 on U. After fixing E the coefficient
on V is s_i(x)+r/(1+r). For r outside GF(2^64) it cannot vanish.
Inside that subfield the sender checks (1+s_i(x))r ≠ s_i(x) directly.
Two addresses differing just in bit i give the same suffix
and distinct coefficients. Their pair specifies both a reading on V
and one on E, which goes to the next fold. Reject leftover pairs after
the last fold. Later folds only need the surviving paired addresses.

Let w be the original new stage width, G the polynomial vanishing at
the t openings, and L_x the suffix reading taking new basis element j
to old basis element w*j at x. Use G(Y)Y^k for 0 ≤ k < h in each free
lane. The first folds use h = 0,12,3 respectively. Later folds can
reserve h = 1 on stages with incoming queries. Count those slots even
when there is no carry. The remaining lane indices are consecutive
from zero. Their old basis products have successive degrees in
X = s_{i+1}(x), with nonzero leading coefficients. The low test asks
for independence of the following forms on h polynomials:

    ∑ k, L_x(G Y^k) P_k(X),    deg P_k < number of free lanes.

For the current reading with weights v choose a nonzero pivot p with
greatest available dimension. Replace e_p by (X+x')e_p at x'=X(x),
and other e_k by v_p e_k + v_k e_p. This parametrizes the kernel exactly.
Each transfer fits the pivot's capacity. Evaluation at remaining points
gives the determinant updates in independent. Rejection is conservative.

### Remaining free space W · Fold.recovery

Use each higher slot in a free lane as a leading index. First compensate
using the t low coefficients for the openings, then the h degrees above
them for the inherited readings. All compensators have smaller flat index.
The compensators lie below every chosen leading index. This gives a
basis of a usable subspace W fixed by positions alone. At fixed E each
inherited constraint varies by a nonzero scalar times the same suffix
functional. Drop that scalar before picking compensators. Neither r nor
any OOD draw enters W.

With E fixed, an anchor slope and a fresh endpoint difference each
read V at an independent suffix point, up to a nonzero factor. A fresh
pair also prescribes its projection on the next word. Carry it to the
next fold, along with projected anchors only at stage boundaries.
Given an exit reading e and slope d, the two endpoint readings are
e+r·d and e+(1+r)·d. Thus all slopes and a projected anchor at the
stage exit determine its prescribed entry.
An incoming evaluation with head p reads V with factor (p+r)/(1+r).
The sender excludes p=r. Within one fold the incoming points, anchor
suffixes and fresh points have distinct draw labels. Drop coordinates
above the bit length of m−1. Their common weight is nonzero on release
because the sender excludes OOD coordinates equal to one. Normalize
by these factors. Fold.Source.zero derives the OOD equation from the
transmitted fields. Block.probe_zero then restricts it to the odd prefix.

### Why the local inputs are uniform

At fixed exit the two sumcheck forms on V have weights r Q₀/(1+r)
and (Q₀+Q₁)/(1+r). Fold.unpack scales the first by (1+r)/r. Multiply
the second by 1+r and add the scaled first. This gives Q₀ and Q₁.
Divide both by α times Fold.gain, the product of earlier even weights.

Block.normalized proves the following identity for the prepared plan.
Each chosen weight enters Q at its leading index via the even ancestors
in Fold.pair. Its multiplier is exactly α times Fold.gain. The compensators
use only unselected indices. The OOD and link mixes add fixed terms.
Thus each normalized reading of a free direction is its selected weight
plus Block.background evaluated with all selected weights erased.

Lean proves distinctness of the marked addresses and uniformity of
this translation on the entire tape. The OOD coordinates are unchanged.
No conditioning on release or independence between folds is needed.
Fold.change uses the same addresses for the private changes. Fold.sums_change
proves the sumcheck identity directly from the transmitted messages.

### Where the human rank argument ends

Fold.corrections constructs compensating coefficients from the public
position data alone. Block.fixed proves all direct readings vanish on
each corrected direction. Fold.directions inserts the prescribed leading
ones and proves no correction can touch another pivot.

Lean checks the thirteen lists of leading indices from the schedule
and proves a nonzero doubled minor exists for each scalar. See Fold.valid,
Leading.independent and Fold.rankLoss. Block.failure transfers the bound
to the translated inputs on the public tape.
-/

private theorem moves {view : Word →ₗ[F] View} {stage : Stage view s.logN s.shape.depth}
    (c : Coins s) (t : Input s) (L : Fin 3 → Fin (2^s.shape.depth))
    {k : ℕ} (hk : 0 < k)
    (enc : stage.encode = leaves c.code t)
    (opened : ∀ j, stage.opened ((addr _).symm (c.sample j)))
    (v : Secret → Word) (fixed : ∀ a, view (v a) = 0)
    (bound : ∀ a j, (lane c t (v a) (L j)).natDegree < s.queries + k)
    (spec : ∀ a, Reserve c t L k (v a) a) : stage.Moves v := by
  intro i hidden a b same
  change stage.encode (v a) i = stage.encode (v b) i at same
  funext j
  let f := fun x => lane c t (v x) (L j)
  have deg (x) : (f x).natDegree ≤ s.queries := by
    by_contra! lt
    have e := spec x j ⟨(f x).natDegree-s.queries,by have := bound x j; unfold f at *; omega⟩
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
  have head (x) : (f x).coeff s.queries = x j := by simpa [f] using spec x j ⟨0,hk⟩
  rw [← head a,← head b,zero]

theorem sufficient {p : Plan} {c : Claim} (shape : Bases p)
    (eqs : Equations p c) {keep : Finset Index} (links : Links p keep) (fill : Fill p keep) : p.Private c := by
  constructor
  · intro delta valid
    obtain ⟨u,hu,_⟩ := fill (kept p keep delta) 0
    have hv := eqs.replay links delta valid u (by rw [map_sub,hu,sub_self])
    rw [map_sub,sub_eq_zero] at hv
    exact ⟨u,hv.symm⟩
  · choose u spec using fill 0
    let v := scatter ∘ u
    have fixed (a) : p.view (v a) = 0 := by
      have hv := eqs.replay links 0 (map_zero _) (u a) (by rw [zero_sub,map_neg,(spec a).1,neg_zero])
      rwa [zero_sub,map_neg,neg_eq_zero] at hv
    refine ⟨u,fixed,?_,?_,?_⟩
    · exact moves (s := S₁) (view := p.view) (stage := p.tape.first) p.first Plan.start smallLane (k := 9) (by decide) rfl
        (fun j => ⟨j,rfl⟩) v fixed (fun a => shape.first (u a)) (fun a => (spec a).2.1)
    · exact moves (s := S₂) (view := p.view) (stage := p.tape.middle) p.second p.middle smallLane (k := 27) (by decide) rfl
        (fun j => ⟨j,rfl⟩) v fixed (fun a => shape.second (u a)) (fun a => (spec a).2.2.1)
    · exact moves (s := S₃) (view := p.view) (stage := p.tape.last) p.third p.last largeLane (k := 6) (by decide) rfl
        (fun j => ⟨j,rfl⟩) v fixed (fun a => shape.third (u a)) (fun a => (spec a).2.2.2)

variable {base : Crossing.Input n → Plan} {release : Draws n → Bool} {c : Claim}

theorem Certificate.exception (cert : Certificate base release c) :
    (Draw.uniform (Draws n)).prob (fun z => release z = true ∧ ¬(prepare base z).Private c) ≤
      13 * ((2:ℝ)^19 / 2^256) := by
  let d := Draw.uniform (Draws n)
  let fails := fun i z => (cert.fold i).bad ((cert.fold i).inputs (prepare base) z)
  have one (i) : d.prob (fails i) ≤ (2:ℝ)^19 / 2^256 :=
    (cert.fold i).failure (prepare base)
  refine le_trans (d.prob_mono ?_) (by simpa using Crossing.unionBound d fails one)
  rintro z _ ⟨pass,h⟩
  by_contra! no
  exact h (sufficient (cert.encoders z).ordered (cert.equations z pass)
    (cert.pattern.links (cert.covered z pass)) (cert.solve z pass no))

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
    (x : Word) (valid : c.form x = c.target)
    (l : Log (Trees.Oracle F)) (D : Draws n → View → Trees.Observer F)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ z y, Trees.Limited b (D z y)) :
    let draws := Draw.uniform (Draws n)
    let tape := fun z => (prepare base z).tape
    |draws.mean (fun z => if release z then (tape z).real l (D z) x else abort) -
     draws.mean (fun z => if release z then (tape z).simulateFrom l (D z) c.dummy else abort)| ≤
      error a b := by
  exact (Plan.advantage _ (prepare base) release abort x valid l D prior cap).trans
    (add_le_add (le_refl _) cert.exception)

/-- The concrete target for one attempt at a certified query pattern. -/
theorem outerPrivacy (cert : Certificate base release c) (abort : ℝ)
    (x : Word) (valid : c.form x = c.target)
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
