import Privacy.MaskSupport
import Privacy.Replay
import Privacy.Degree
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Outer proof only. All field draws, including the public mask weights,
are coordinates of a single uniform vector. Query positions can be fixed
arbitrarily before those draws. The score is only for the proof. -/
noncomputable section
namespace Ironwood.Privacy.RS.Offline
open Drift.Core Polynomial Concrete Ironwood.Inner
open Ironwood.Composition (Word)
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

theorem cramer (p : Plan) : p.square (direction p) = (matrix p).det • ((0,1) : Wire × F) := by
  apply pack.injective
  rw [map_smul]
  have h := Matrix.mulVec_cramer (matrix p) (pack (0,1))
  rw [matrix,LinearMap.toMatrix'_mulVec] at h
  exact h

theorem full (p : Plan) (h : (matrix p).det ≠ 0) : p.FullRank := by
  intro v hv
  by_contra ne
  apply h
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v,ne,?_⟩
  rw [matrix,LinearMap.toMatrix'_mulVec,LinearMap.comp_apply,hv,map_zero]

/-- Eliminate degree 12 between two short lanes of the last stage. -/
def cancel (a b : F[X]) := b.coeff 12 • a - a.coeff 12 • b

def first (p : Plan) := lane p.first Plan.start (scatter (direction p)) 1
def second (p : Plan) := lane p.second p.middle (scatter (direction p)) 15
def third (p : Plan) :=
  let v := scatter (direction p)
  cancel (lane p.third p.last v 17) (lane p.third p.last v 19)

def score (p : Plan) : F :=
  (matrix p).det * (first p).coeff 56 * (second p).coeff 38 * (third p).coeff 11

private theorem separates (c : Coins s) (t : Input s) (v : Word)
    (q : F[X]) (degree : q.natDegree ≤ s.queries) (nz : q.coeff s.queries ≠ 0)
    (vanish : ∀ i, leaves c.code t v i = 0 → q.eval (c.code.points (addr _ i)) = 0)
    (opened : ∀ j, leaves c.code t v ((addr _).symm (c.sample j)) = 0)
    (i : BitPath s.logN) (hidden : ¬∃ j, (addr _).symm (c.sample j) = i) :
    ∃ k, leaves c.code t v i k ≠ 0 := by
  let f := c.code.points ∘ c.sample
  let S := Finset.univ.image f
  let x := c.code.points (addr _ i)
  have outside : x ∉ S := by
    intro hx
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hx
    exact hidden ⟨j,(Equiv.symm_apply_eq _).mpr (c.code.points.injective hj)⟩
  have size : S.card = s.queries := by
    rw [Finset.card_image_of_injective _ (c.code.points.injective.comp c.sample.injective),
      Finset.card_univ,Fintype.card_fin]
  by_contra! h
  have tooMany : (insert x S).card ≤ q.natDegree := by
    apply card_le_degree_of_subset_roots
    intro y hy
    apply (mem_roots (show q ≠ 0 by intro e; apply nz; rw [e,coeff_zero])).mpr
    change y ∈ insert x S at hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact vanish i (funext h)
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    have e := vanish _ (opened j)
    rw [(addr s.logN).apply_symm_apply (c.sample j)] at e
    exact e
  rw [Finset.card_insert_of_notMem outside,size] at tooMany
  exact Nat.not_succ_le_self _ (tooMany.trans degree)

private theorem atZero (c : Coins s) (t : Input s) (v : Word)
    (i : BitPath s.logN) (h : leaves c.code t v i = 0) (j : Fin (2^s.shape.depth)) :
    (lane c t v j).eval (c.code.points (addr _ i)) = 0 :=
  congrFun h ((Ironwood.Coding.index _).symm j)

theorem Bases.last {p : Plan} (h : Bases p) : (third p).natDegree ≤ 11 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp only [third,cancel,coeff_sub,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul]
  by_cases e : i = 12
  · rw [e,mul_comm,sub_self]
  have gt : 12 < i := by omega
  rw [natDegree_le_iff_coeff_eq_zero.mp (h.left _) _ gt,
    natDegree_le_iff_coeff_eq_zero.mp (h.right _) _ gt,mul_zero,mul_zero,sub_self]

private theorem disclosed {view : Word →ₗ[F] View} {d b : ℕ} (t : Stage view d b)
    {v : Word} (hv : view v = 0) (i : BitPath d) (hi : t.opened i) : t.encode v i = 0 := by
  rw [t.agrees v i hi,hv,← map_zero view,← t.agrees 0 i hi,map_zero]
  rfl

private theorem unscale {view : Word →ₗ[F] View} {d b : ℕ} (t : Stage view d b)
    {v : Word} {a : F} (h : t.Moves (a • v)) : t.Moves v := by
  intro i hi
  obtain ⟨j,hj⟩ := h i hi
  refine ⟨j,fun e => hj ?_⟩
  rw [map_smul,Pi.smul_apply,Pi.smul_apply,e,smul_zero]

/-- No separate assumption about any individual hidden leaf. -/
theorem check {p : Plan} {c : Claim} (h : score p ≠ 0)
    (short : Bases p) (eqs : Equations p c) : p.Check c := by
  have restore := eqs.replay
  simp only [score,ne_eq,mul_eq_zero,not_or] at h
  obtain ⟨⟨⟨det,one⟩,two⟩,three⟩ := h
  have rank := full p det
  refine ⟨rank,restore,?_⟩
  intro r hr
  let v := scatter (direction p)
  have hw : p.wire v = 0 := by
    have e := congrArg Prod.fst (cramer p)
    change p.wire v = (matrix p).det • (0 : Wire) at e
    rwa [smul_zero] at e
  have hv : p.view v = 0 := by
    have e := restore 0 (map_zero _) (direction p) (by rw [map_sub,map_zero,hw,sub_self])
    rwa [zero_sub,map_neg,neg_eq_zero] at e
  have scale : v = (matrix p).det • scatter r := by
    have e : direction p = (matrix p).det • r :=
      rank.bijective.1 (by rw [cramer,map_smul,hr])
    exact (congrArg scatter e).trans (map_smul _ _ _)
  refine ⟨unscale _ (a := (matrix p).det) ?_,unscale _ (a := (matrix p).det) ?_,
    unscale _ (a := (matrix p).det) ?_⟩
  · rw [← scale]
    exact separates p.first Plan.start v (first p) (short.first _) one
      (fun i e => atZero _ _ _ i e 1) (fun j => disclosed p.tape.first hv _ ⟨j,rfl⟩)
  · rw [← scale]
    exact separates p.second p.middle v (second p) (short.second _) two
      (fun i e => atZero _ _ _ i e 15) (fun j => disclosed p.tape.middle hv _ ⟨j,rfl⟩)
  · rw [← scale]
    refine separates p.third p.last v (third p) short.last three ?_
      (fun j => disclosed p.tape.last hv _ ⟨j,rfl⟩)
    intro i e
    simp only [third,cancel,eval_sub,eval_smul]
    rw [atZero p.third p.last v i e 17,atZero p.third p.last v i e 19,smul_zero,smul_zero,sub_self]

variable {K : Type} [Field K] [Fintype K] {n : ℕ}

private theorem zeros (p : MvPolynomial (Fin n) K) (h : p ≠ 0) :
    (Draw.uniform (Fin n → K)).prob (fun c => MvPolynomial.eval c p = 0) ≤
      (p.totalDegree : ℝ) / Fintype.card K := by
  have z := (NNRat.cast_le (K := ℝ)).mpr (MvPolynomial.schwartz_zippel_totalDegree h Finset.univ)
  have cast (a : ℕ) : (((a : ℚ≥0)^n : ℚ≥0) : ℝ) = (a : ℝ)^n := by
    rw [← Nat.cast_pow, NNRat.cast_natCast, Nat.cast_pow]
  simpa [Draw.prob,Draw.mean_uniform,Finset.sum_boole,Fintype.card_fun,cast] using z

def coefficient {s : Ironwood.Outer.Schedule} (c : Coins s) (t : Input s)
    (i : Fin (2^s.shape.depth)) (k : ℕ) : Masks →ₗ[F] F :=
  (lcoeff F k).comp ((degreeLT F _).subtype.comp
    (c.code.basis.toLinearMap.comp ((LinearMap.proj ((Ironwood.Coding.index _).symm i)).comp
      (t.comp scatter))))

/-- Public entry bounds, each tested algebraically on a single mask coordinate.
The two terminal lanes need only degrees 11 and 12. -/
structure Costs (plan : (Fin n → F) → Plan) (factor : (Fin n → F) → F) : Prop where
  wire : Entries plan
  restore : Degree 251 factor
  one : ∀ j, Degree 4 fun z =>
    coefficient (plan z).first Plan.start 1 56 (Pi.single j 1)
  two : ∀ j, Degree 8 fun z =>
    coefficient (plan z).second (plan z).middle 15 38 (Pi.single j 1)
  last : ∀ i, i = 17 ∨ i = 19 → ∀ k, k = 11 ∨ k = 12 → ∀ j, Degree 8 fun z =>
    coefficient (plan z).third (plan z).last i k (Pi.single j 1)

theorem Costs.bound {plan : (Fin n → F) → Plan} {factor : (Fin n → F) → F}
    (h : Costs plan factor) : Degree 65284 (fun z => factor z * score (plan z)) := by
  have lead {d : ℕ} (a : (Fin n → F) → Masks →ₗ[F] F)
      (ha : ∀ j, Degree d fun z => a z (Pi.single j 1)) :=
    Degree.apply a (fun z => direction (plan z)) ha h.wire.numerator
  have one := lead (fun z => coefficient (plan z).first Plan.start 1 56) h.one
  have two := lead (fun z => coefficient (plan z).second (plan z).middle 15 38) h.two
  have last (i) (hi : i = 17 ∨ i = 19) (k) (hk : k = 11 ∨ k = 12) :=
    lead (fun z => coefficient (plan z).third (plan z).last i k) (h.last i hi k hk)
  have left := last 17 (.inl rfl)
  have right := last 19 (.inr rfl)
  have minor := ((right 12 (.inr rfl)).mul (left 11 (.inl rfl))).sub
    ((left 12 (.inr rfl)).mul (right 11 (.inl rfl)))
  simp only [score,third,cancel,coeff_sub,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul]
  exact h.restore.mul (((h.wire.determinant.mul one).mul two).mul minor)

/-- Reserve coordinate zero for the public scalar. The input plan
supplies the ordinary bases and the other public data, including the
mixes computed for this encoder. Both commitments and openings use
the resulting plan. The final code is unchanged. -/
def ts02 (raw : (Fin (n+1) → F) → Plan) (z : Fin (n+1) → F) : Plan :=
  let p := raw z
  { p with
    first := {p.first with code := recode p.first.code Taps.initial.read Taps.initial.twice (z 0)}
    second := {p.second with code := recode p.second.code Taps.middle.read Taps.middle.twice (z 0)} }

private theorem installed {raw : (Fin (n+1) → F) → Plan} {z : Fin (n+1) → F}
    (h : Bases (raw z)) : Bases (ts02 raw z) :=
  ⟨Taps.initial.ordered h.one _, Taps.middle.ordered h.two _, h.three⟩

/-!
## Human review for TS02

Fix any distinct samples. Check that the plan uses independent uniform
field coordinates for the basis scalar z, mask weights, multiplier α,
folds, OOD points and mixes. Check the original degree ordering and use
`recode` with the same z and `Taps.initial`, `Taps.middle` respectively.
Keep the third basis unchanged. This gives `Bases` by `Taps.ordered`.

* `equations`. Use α times the terminal head determinant times all
  r(1+r) as factor. Check mask disjointness and the updates in `Batches`.
  The first form is the claim plus α times the mask announcement. Each
  mix adds only combinations of transmitted fields. The final form acts
  on the terminal word. Lean then reconstructs every omitted field.
* `costs`. A mask coefficient gains one degree per fold. Ordinary
  openings see no z by the two quiet lemmas. A folded reading also
  pays for its stage folds and z. OOD evaluation uses at most 20 bits,
  reduced to 19 for slopes and endpoints. The public pairing weights
  start at degree 2 and after fold i ≥ 1 have degree at most i+19
  including mixes. The factor costs 32·7+26+1. Compare to `stageCost`.
  Lean sums these bounds and accounts for the four Cramer numerators.
* `possible`. Show the product is a nonzero polynomial. Its degree is
  below the field size, so a good point exists. Specialize the 32 head
  points to the first 32 Boolean addresses to see the head determinant.
  For the score, keep the highest mask-weight terms in the 26 sumcheck
  fields to remove the application and mixes. Then take the highest z
  terms in the 94 folded readings. By `Taps.eliminate` these give the
  taps up to invertible interpolation. Both steps also apply to Cramer
  numerators since the replaced column is zero on these fields.
  At fixed exit scale degree j by u^j, and its public weights and suffix
  odds reciprocally. After interpolating the low coefficients the
  contributions from higher degrees have positive powers of u. At zero
  the three blocks in benchmarks/offline-privacy/response.py have ranks
  44, 106 and 219. The last block moves lanes 17 and 19 independently
  in degrees 11 and 12. In each earlier block check the response to
  the first fresh U reading. Varying suffix bit 10 then 9 sees the exit
  alone, carrying movement from 1584 through 623 to 897. Each minor can
  use a different specialization since nonzero polynomials multiply.

The last argument, the individual entry laws and the correspondence
between this plan and the implementation remain outside Lean.
-/

/-- The white-box boundary for a fixed query schedule. The extra factor
covers public reconstruction denominators such as the terminal head.
Neither the test polynomial nor its nonvanishing proof sees a witness. -/
structure Certificate (raw : (Fin (n+1) → F) → Plan) (c : Claim) where
  factor : (Fin (n+1) → F) → F
  costs : Costs (ts02 raw) factor
  possible : ∃ z, factor z * score (ts02 raw z) ≠ 0
  bases : ∀ z, Bases (raw z)
  equations : ∀ z, factor z ≠ 0 → Equations (ts02 raw z) c

/-- No runtime rank or leaf test. The observer can use the entire public
tape. Only the real experiment receives the private word. -/
theorem privacy {raw : (Fin (n+1) → F) → Plan} {c : Claim} (cert : Certificate raw c)
    (x : Word) (valid : c.form x = c.target)
    (l : Log (Trees.Oracle F)) (D : (Fin (n+1) → F) → View → Trees.Observer F)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ z y, Trees.Limited b (D z y)) :
    let draws := Draw.uniform (Fin (n+1) → F)
    let plan := ts02 raw
    |draws.mean (fun z => (plan z).tape.real l (D z) x) -
     draws.mean (fun z => (plan z).tape.simulateFrom l (D z) c.dummy)| ≤
      ((a:ℝ) + b + 65284) / 2^128 := by
  let draws := Draw.uniform (Fin (n+1) → F)
  let plan := ts02 raw
  let eps := ((a:ℝ) + b) / 2^128
  obtain ⟨pol,deg,identity⟩ := cert.costs.bound
  dsimp only at identity
  obtain ⟨point,good⟩ := cert.possible
  have nz : pol ≠ 0 := by
    intro h
    apply good
    rw [← identity,h,map_zero]
  have err := zeros pol nz
  rw [show Fintype.card F = 2^128 from card_gf128,Nat.cast_pow,Nat.cast_ofNat] at err
  have size : (pol.totalDegree : ℝ) ≤ 65284 := by exact_mod_cast deg
  dsimp only
  rw [add_div,← Draw.mean_sub]
  refine le_trans (draws.abs_mean_le _) ?_
  refine le_trans ?_ (add_le_add (le_refl _) (err.trans (div_le_div_of_nonneg_right size (by positivity))))
  change _ ≤ eps + draws.prob _
  rw [← draws.mean_const eps, Draw.prob, ← Draw.mean_add]
  apply Draw.mean_mono
  intro z _
  split
  · have bound : |(plan z).tape.real l (D z) x -
        (plan z).tape.simulateFrom l (D z) c.dummy| ≤ 1 := by
      unfold Tape.real Tape.simulateFrom
      apply Tape.average
      intro r
      unfold Tape.realAt Tape.idealAt
      exact abs_sub_le_iff.mpr
        ⟨(sub_le_self _ (evalProb_nonneg _ _ _)).trans (evalProb_le_one _ _ _),
         (sub_le_self _ (evalProb_nonneg _ _ _)).trans (evalProb_le_one _ _ _)⟩
    exact bound.trans (le_add_of_nonneg_left (by unfold eps; positivity))
  · rename_i good
    rw [add_zero]
    rw [identity,mul_eq_zero,not_or] at good
    exact (check good.2 (installed (cert.bases z)) (cert.equations z good.1)).privacy l (D z) x valid prior (cap z)

/-- The same bound for any independent law on the query sets. The
observer may choose a different test after seeing the positions. -/
theorem allQueries {Q : Type} (queries : Draw Q)
    {raw : Q → (Fin (n+1) → F) → Plan} {c : Claim}
    (cert : ∀ q, Certificate (raw q) c) (x : Word) (valid : c.form x = c.target)
    (l : Log (Trees.Oracle F)) (D : Q → (Fin (n+1) → F) → View → Trees.Observer F)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ q z y, Trees.Limited b (D q z y)) :
    let draws := Draw.uniform (Fin (n+1) → F)
    |queries.mean (fun q => draws.mean (fun z => (ts02 (raw q) z).tape.real l (D q z) x)) -
     queries.mean (fun q => draws.mean (fun z => (ts02 (raw q) z).tape.simulateFrom l (D q z) c.dummy))| ≤
      ((a:ℝ) + b + 65284) / 2^128 :=
  Tape.average queries _ _ (fun q => privacy (cert q) x valid l (D q) prior (cap q))

end Ironwood.Privacy.RS.Offline
