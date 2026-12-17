import Rust.PadEval

/-! Relate the terms of the native bridge to the linear part of the
opening. Public and private circuit terms are kept separate here. -/
noncomputable section
namespace Ironwood.Verifier.Rust.PadSum
open epoch_joinsplit.field.gf128 Ironwood.Composition Ironwood.Inner DriftLab
set_option maxHeartbeats 1200000
set_option maxRecDepth 500

private theorem sc (v : Word) (k : F128) (n : ℕ) (p : Messages (Slot × Slot) n)
    (w : SC.Coins F128 n) :
    (pairs v (Driver.flatten n p)
      ((Driver.flatten n w).map fun x => (k*x.1,k*x.2))).sum =
      k * SC.dot n w (gather (Prod.map (get v) (get v)) n p) := by
  induction n with
  | zero => simp [pairs,Driver.flatten,SC.dot]
  | succ n ih =>
    obtain ⟨⟨a,b⟩,p⟩ := p
    obtain ⟨⟨x,y⟩,w⟩ := w
    simp only [pairs,Driver.flatten,List.map_cons,List.zipWith_cons_cons,List.sum_cons,
      gather,Prod.map,SC.dot]
    unfold pairs at ih
    rw [ih]
    ring

private theorem frob (v : Word) (k : F128) (n : ℕ) (p : Messages Slot n)
    (w r : Messages F128 n) :
    (terms v (Driver.flatten n p) (switchWeights k (Driver.flatten n w)
      ((Driver.flatten n r).map fun x => (Frobenius.phi 1).symm x))).sum =
      linearTerms n w (gather (get v) n p) + k * rootTerms n r (gather (get v) n p) := by
  induction n with
  | zero => simp [terms,Driver.flatten,linearTerms,rootTerms]
  | succ n ih =>
    obtain ⟨a,p⟩ := p
    obtain ⟨x,w⟩ := w
    obtain ⟨y,r⟩ := r
    simp only [terms,switchWeights,Driver.flatten,List.map_cons,List.zipWith_cons_cons,
      List.sum_cons,gather,linearTerms,rootTerms]
    unfold terms switchWeights at ih
    rw [ih]
    ring

private theorem lane {n : ℕ} (v : Word) (k : F128) (p : Fin n → Slot) (w : Fin n → F128) :
    (terms v (List.ofFn p) (List.ofFn fun i => k*w i)).sum =
      k * ∑ i, w i * get v (p i) := by
  rw [Finset.mul_sum,← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [terms]
  · intro i hi hj
    simp only [terms,List.getElem_zipWith,List.getElem_ofFn,mul_assoc]

def contribution (L : Layout) (v : Word) (b : Batch) :=
  let z := b.response.plan
  let u := b.response.u
  let pads := L.readPads v
  padLinear gf128Grid z.coins z.cipher pads + b.response.y*pads.b + u^2*get v L.c +
    b.a*(rootTerms 7 (Switch.weights 7 z.coins.rho).2 pads.frob + u*get v L.r) +
    b.d*(lambda z.coins*pads.a + u^2*get v L.s)

theorem total_eq (L : Layout) (v : Word) {port t schedule vc b alpha}
    (rep : BridgeProof.Represents port t schedule vc b alpha) :
    total L v vc.batch = contribution L v b := by
  simp only [total,rep.base.l_a,rep.base.l_b,rep.right,rep.left,rep.y,rep.response,rep.base.lambda,
    rep.base.rho,rep.base.roots,rep.base.l_sumcheck,rep.base.l_skip]
  rw [sc,frob,lane]
  simp only [contribution,padLinear,Layout.readPads,skipTarget,terms,
    List.zipWith_cons_cons,List.zipWith_nil_left,List.sum_cons,List.sum_nil]
  ring

/-- Before the final pairing, only public word pairs are multiplied by
the all-ones coefficient of the equality table. -/
def circuitWord (p : Fin N → Option Slot) (I : Circuit) (v : Word) (factor : F128) (i : Fin N) :=
  if i.val < 13 then factor * Layout.restore p (I.publicBits ()) 0 i else (p i).elim 0 (get v)

private theorem split_pairing (L : Layout) (I : Circuit) (v : Word) (b : Batch) (f : F128) :
    pairing b.response.plan.coeff (circuitWord L.privateAt I v f) =
      pairing b.response.plan.coeff (L.words I v) - Fold.publicTerm L I b +
        Fold.publicTerm L I b * f := by
  rw [Fold.publicTerm,pairing,pairing,pairing,Finset.sum_mul,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases pub : i.val < 13
  · simp only [circuitWord,Layout.words,Layout.restore,ite_eq_left pub]
    ring
  · simp only [circuitWord,Layout.words,Layout.restore,ite_eq_right pub]
    cases L.privateAt i <;> simp [Composition.get]

private theorem separate (x p t h a b l r s c u X Y k d w : F128) :
    Linear.residual (x+p) t h a b l r s c u X Y k d - (t+X^2+k*X+d*Y+w) =
      p + Y*b + u^2*c + k*(h+u*r) + d*(l*a+u^2*s) + (x - w) := by
  unfold Linear.residual
  abel

private theorem form_dot {f : Word → GF128} (a : Form f) (v : Word) :
    Outer.Equation.dot a.coeff v = f v - a.offset := by
  exact (sub_eq_iff_eq_add'.mpr (a.correct v)).symm

attribute [local irreducible] Layout.mixed pairing Layout.words
private theorem mixed_dot (L : Layout) (I : Circuit) (v : Word) (b : Batch) :
    Outer.Equation.dot (L.mixed I b.response b.a b.d).coeff v =
      contribution L v b + (pairing b.response.plan.coeff (L.words I v) - Fold.publicTerm L I b) := by
  have off := Fold.offset L I b 0
  change (L.mixed I b.response b.a b.d).offset + 0*(0 + b.mu) = _ at off
  rw [zero_mul,add_zero,BridgeProof.rhs,mul_zero,add_zero] at off
  rw [form_dot (L.mixed I b.response b.a b.d) v,off]
  let z := b.response.plan
  let pads := L.readPads v
  exact separate (pairing z.coeff (L.words I v)) (padLinear gf128Grid z.coins z.cipher pads)
    (Opening.target z) (rootTerms 7 (Switch.weights 7 z.coins.rho).2 pads.frob)
    pads.a pads.b (lambda z.coins) (get v L.r) (get v L.s) (get v L.c)
    b.response.u b.response.x b.response.y b.a b.d (Fold.publicTerm L I b)

theorem linear (L : Layout) (I : Circuit) (word rs : List F128) (b : Batch) :
    Fold.linearValue L I b word rs =
      contribution L (Fold.pulledTable word rs) b +
        pairing b.response.plan.coeff (circuitWord L.privateAt I (Fold.pulledTable word rs) rs.prod) := by
  rw [Fold.linearValue,mixed_dot,split_pairing,add_assoc]

end Ironwood.Verifier.Rust.PadSum
