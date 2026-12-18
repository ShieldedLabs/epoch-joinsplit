import Review.Challenges.Transcript

/-! The two links move an equation between table layouts. The public
claim transfers by precomposition with the inverse layout. The mask
coefficient moves forward with the column since the split preserves dot
products. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Outer Inner Binary Folding
open Privacy.RS Privacy.RS.Concrete Privacy.RS.Query
open scoped Classical
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

variable {s : Schedule} {b : Shape} {a : Stage s} {x : State F s.shape 0}
    {v : Fin x.count → F}

def mix (a : Stage s) (x : State F s.shape 0) (v : Fin x.count → F) :
    Link.Index x s.queries → F :=
  Sum.elim a.r.anchors (Sum.elim v a.r.links)

private theorem batch (u : Table F s.shape.m 0) :
    Equation.dot (x.ordinary.batch x.fresh v).linear u =
      Equation.dot x.ordinary.linear u + ∑ j, v j * eval (x.fresh j).point u := by
  simp only [Equation.dot,Binary.Sum.batch,LinearMap.coe_mk,AddHom.coe_mk,eval,
    add_mul,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

private theorem push (layout : Sender.Split s b)
    (preserve : ∀ u t, Equation.dot (layout u) (layout t) = Equation.dot u t)
    (u : Table F s.shape.m 0) (i : Bits b.depth) (j : Bits b.m) :
    Equation.dot u (layout.symm (Equation.basisVector i j)) = layout u i j := by
  rw [← preserve,layout.apply_symm_apply]
  simp [Equation.dot,Equation.basisVector,ite_and]

theorem Aligned.carry (ok : Aligned a (Nat.zero_le _) x v)
    (layout : Sender.Split s b)
    (preserve : ∀ u t, Equation.dot (layout u) (layout t) = Equation.dot u t)
    (code : ∀ u i, Boundary.encode u i.val = a.c.code.encode u i)
    (values : Fin s.queries → F) :
    (Boundary.carry (s := s) (b := b) (fun u i => Boundary.encode u i.val)
      layout.symm x a.c.sample values (mix a x v)).linear =
    Running.vector (Running.transfer a.r a.q a.c layout) +
      a.α • layout (Running.out a.c a.t (scatter a.mask)) := by
  funext i j
  let u := layout.symm (Equation.basisVector i j)
  have eq := congrArg (fun q => Equation.dot q u) ok.coeff
  simp only [batch,Stage.coeff,Running.dot_add,Running.dot_vector] at eq
  rw [push layout preserve (Running.out a.c a.t (scatter a.mask))] at eq
  simp only [Boundary.carry,mix,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Running.vector,Running.transfer,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul,Pi.add_apply,Pi.smul_apply,ok.anchors,code]
  simp only [Equation.dot,LinearMap.coe_mk,AddHom.coe_mk,eval,Running.out,u] at eq ⊢
  linear_combination eq

end Review.Fields
