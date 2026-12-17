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

/-- Retained coordinates plus the three high tails at each stage. -/
abbrev Output (keep : Finset Index) := (↥keep → F) × (Fin 3 → Fin 9 → F) × (Fin 3 → Fin 27 → F) × (Fin 3 → Fin 6 → F)

def output (p : Plan) (keep : Finset Index) (m : Masks) : Output keep :=
  let v := scatter m
  (kept p keep v,
   fun j i => (lane p.first Plan.start v (smallLane j)).coeff (S₁.queries + i.val),
   fun j i => (lane p.second p.middle v (smallLane j)).coeff (S₂.queries + i.val),
   fun j i => (lane p.third p.last v (largeLane j)).coeff (S₃.queries + i.val))

private theorem output_size_aux (K I : Type) [Fintype K] [Fintype I] [DecidableEq I] :
    Fintype.card ((I → K) × (Fin 3 → Fin 9 → K) × (Fin 3 → Fin 27 → K) ×
      (Fin 3 → Fin 6 → K)) = Fintype.card K ^ (Fintype.card I + 126) := by
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,← pow_mul,← pow_add]

private theorem output_size (keep : Finset Index) :
    Fintype.card (Output keep) = Fintype.card F ^ (Fintype.card ↥keep + 126) :=
  output_size_aux F ↥keep

/-- The local coordinates must be jointly uniform before any refusals.
Only the marginal law of each individual fold is used. -/
structure Block (n : ℕ) where
  size : ℕ
  small : size ≤ 512
  inputs : (Fin n → F) → Crossing.Input size
  pivots : Pivots inputs
  forms : ℕ
  free : ℕ
  system : Crossing.Family size forms free
  check : Crossing.Pencils system

def Block.bad (b : Block n) := Crossing.deficient b.system

structure Certificate (plan : (Fin n → F) → Plan) (release : (Fin n → F) → Bool) (c : Claim) where
  encoders : ∀ z, Encoders (plan z)
  keep : Finset Index
  links : ∀ z, release z = true → Links (plan z) keep
  equations : ∀ z, release z = true → Equations (plan z) c
  fold : Fin 13 → Block n
  steps : ∀ z, release z = true → Nonempty (Steps (Fintype.card ↥keep + 126) (output (plan z) keep)
    (r := fun i => (fold i).forms) (d := fun i => (fold i).free)
    (fun i => (fold i).system ((fold i).inputs z)))

theorem Certificate.solve {plan : (Fin n → F) → Plan} {release : (Fin n → F) → Bool}
    {c : Claim} (cert : Certificate plan release c) (z) (pass : release z = true)
    (good : ∀ i, ¬(cert.fold i).bad ((cert.fold i).inputs z)) : Fill (plan z) cert.keep := by
  intro y a
  obtain ⟨steps⟩ := cert.steps z pass
  let tail := fun (k : ℕ) (j : Fin 3) (i : Fin k) => if i.val = 0 then a j else 0
  obtain ⟨m,h⟩ := steps.solve (output_size cert.keep) good (y,tail 9,tail 27,tail 6)
  obtain ⟨wire,rest⟩ := Prod.mk.inj h
  obtain ⟨one,rest⟩ := Prod.mk.inj rest
  obtain ⟨two,three⟩ := Prod.mk.inj rest
  exact ⟨m,wire,fun j i => congrFun (congrFun one j) i,
    fun j i => congrFun (congrFun two j) i,fun j i => congrFun (congrFun three j) i⟩

/-!
## Human review · constructing the thirteen blocks

Check the identities in Steps, Pivots and Pencils against the sender.
Lean derives Fill and the failure bound from these local checks.

### What does Steps.read count?

Repack the wire and the three high tails per stage into fold coordinates.
The direct part has 1,751 nonzero lanes (15·56 + 15·38 + 31·11),
94 inherited readings (56 + 38), 126 high coefficients (3·(9+27+6))
and 128 terminal entries. The remaining 274 forms are the two sumcheck
values per fold, anchor slopes, fresh differences and incoming projections.
Before filtering, 2,099 + 274 = 2,247 + 126. Omitting k inherited
readings subtracts k from both the direct count and the wire count.
Steps.solve uses the resulting equality to prove the repacking loses
nothing. Check each coordinate on a scattered
mask difference (Steps.agrees). All the operations below are linear for
fixed public coins.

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
slots. Reserve uses monomial coefficients. The degree-ordered basis
change is triangular with nonzero diagonal, so prescribe the high k
and interpolate the low t. Lift a change through earlier folds using
only their even slots, dividing by 1+r each time. These are the changes
in Steps.adjust. Their exit is zero except at the last fold, where the
terminal word is a direct coordinate. This gives Steps.later.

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

### Remaining free space W · benchmarks/offline-privacy/check.py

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
by these factors in read. This gives the OOD part of Steps.diagonal.

### Recovering the input pivots

Take the retained OOD coordinates first. Then take the two sumcheck
forms in order. Their variable parts have weights
r Q₀/(1+r) and (Q₀+Q₁)/(1+r) on V. Conditional on all coins except
the public mask weights, each active coefficient of Q has a distinct
original marked preimage. It has nonzero multiplier α times the product
of preceding even fold weights. Mixes add fixed offsets. Pick the
even ancestors of Q₀ and Q₁ at the leading indices of W. Each first
form entry recovers its Q₀ pivot because all compensators use unpicked
indices. Given Q₀ the second recovers Q₁. If α or a necessary fold
factor vanishes, copy these same pivot weights directly instead. This
choice depends only on the other scalar draws. That is Pivots.recover
on the entire tape before any refusal.
Neither independence across folds nor uniformity after release is used.

### Why each doubled minor exists

Block.bad means dependence of the OOD and sumcheck forms on W. The
offline check verifies one spare dimension and both bit values among
the leading indices for every retained coordinate. Each OOD form is
multiaffine. Its Boolean specializations read individual coefficients
at the leading indices. Thus we can set the other forms to different
coordinate vectors, leaving two columns free (Crossing.Isolated).

For a chosen OOD bit replace its form by both endpoint evaluations.
Take two basis vectors with leading indices u,v differing in that bit.
In odds coordinates the evaluation is a sum of squarefree monomials
indexed by the coefficients. Split it as A + X_i B. In the two-by-two
determinant of A,B the term from u,v has weight u+v−2^i when variable j
has weight 2^j. Every other term weighs less. Thus the endpoint forms
are generically independent. Clearing the common odds factors preserves
nonvanishing. For a sumcheck coordinate the two endpoints differ by a
coordinate vector, and another free coordinate gives independence.
Use the slope and one endpoint instead of the two endpoints. This
preserves their determinant up to sign. The two-by-two polynomial has
degree below the field size, so some specialization makes it nonzero.
Lean proves that these isolated pairs give all required full minors.

A bad value on a line containing a good value is unique by affinity of
one ordinary minor that is nonzero at the good value. Both endpoints
together with the unchanged forms must be dependent at a crossing,
since the bad form is an affine combination of the two endpoints.
The doubled minor ignores the varied coordinate. Lean checks these
steps in Crossing.Pencils.certificate with the slope as the extra form.
Full local ranks now solve every remaining right hand side, which gives
Certificate.solve.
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
  have sub : lane c t (v a - v b) (L j) = f a - f b := by
    simp [f,lane,map_sub]
  have test : Interpolates c t (L j) stage s.queries :=
    of_known (count_openings c stage opened) enc
  have zero : lane c t (v a - v b) (L j) = 0 := by
    apply test _ (by rw [map_sub,fixed,fixed,sub_self])
      (by rw [sub]; simpa using natDegree_sub_le_of_le (deg a) (deg b)) i hidden
    have h : stage.encode (v a - v b) i = 0 := by rw [map_sub,Pi.sub_apply,same,sub_self]
    rw [enc] at h
    exact congrFun h ((Ironwood.Coding.index _).symm (L j))
  rw [sub,sub_eq_zero] at zero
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

variable {plan : (Fin n → F) → Plan} {release : (Fin n → F) → Bool} {c : Claim}

theorem Certificate.exception (cert : Certificate plan release c) :
    (Draw.uniform (Fin n → F)).prob (fun z => release z = true ∧ ¬(plan z).Private c) ≤
      13 * ((2:ℝ)^19 / 2^256) := by
  let d := Draw.uniform (Fin n → F)
  let fails := fun i z => (cert.fold i).bad ((cert.fold i).inputs z)
  have one (i) : d.prob (fails i) ≤ (2:ℝ)^19 / 2^256 := by
    rw [(cert.fold i).pivots.uniform (cert.fold i).bad]
    exact Crossing.squared _ (cert.fold i).check.certificate (cert.fold i).small
  refine le_trans (d.prob_mono ?_) (by simpa using Crossing.unionBound d fails one)
  rintro z _ ⟨pass,h⟩
  by_contra! no
  exact h (sufficient (cert.encoders z).ordered (cert.equations z pass)
    (cert.links z pass) (cert.solve z pass no))

def error (a b : ℕ) : ℝ := ((a:ℝ) + b) / 2^384 + 13 * ((2:ℝ)^19 / 2^256)

theorem budget {a b : ℕ} (cap : a + b ≤ 2^128) : error a b < 1 / (2:ℝ)^233 := by
  have bound : (a:ℝ) + b ≤ 2^128 := by exact_mod_cast cap
  exact lt_of_le_of_lt (add_le_add (div_le_div_of_nonneg_right bound (by positivity))
    (le_refl (13 * ((2:ℝ)^19 / 2^256)))) (by
      rw [show (384:ℕ) = 256 + 128 by decide, pow_add]
      norm_num)

/-- Compare publication and refusal in the two experiments. The observer
sees the entire field tape. The simulator takes just the public claim. -/
theorem privacy (cert : Certificate plan release c) (abort : ℝ)
    (x : Word) (valid : c.form x = c.target)
    (l : Log (Trees.Oracle F)) (D : (Fin n → F) → View → Trees.Observer F)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ z y, Trees.Limited b (D z y)) :
    let draws := Draw.uniform (Fin n → F)
    let tape := fun z => (plan z).tape
    |draws.mean (fun z => if release z then (tape z).real l (D z) x else abort) -
     draws.mean (fun z => if release z then (tape z).simulateFrom l (D z) c.dummy else abort)| ≤
      error a b := by
  exact (Plan.advantage _ plan release abort x valid l D prior cap).trans
    (add_le_add (le_refl _) cert.exception)

/-- The concrete target for one attempt at a certified query pattern. -/
theorem outerPrivacy (cert : Certificate plan release c) (abort : ℝ)
    (x : Word) (valid : c.form x = c.target)
    (l : Log (Trees.Oracle F)) (D : (Fin n → F) → View → Trees.Observer F)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ z y, Trees.Limited b (D z y))
    (queries : a + b ≤ 2^128) :
    let draws := Draw.uniform (Fin n → F)
    let tape := fun z => (plan z).tape
    |draws.mean (fun z => if release z then (tape z).real l (D z) x else abort) -
     draws.mean (fun z => if release z then (tape z).simulateFrom l (D z) c.dummy else abort)| <
      1 / (2:ℝ)^233 :=
  lt_of_le_of_lt (privacy cert abort x valid l D prior cap) (budget queries)

end Ironwood.Privacy.RS.Query
