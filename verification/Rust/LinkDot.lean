import Rust.ChainDot

/-! The two retained links pay for the authenticated positions in
the batched equations. The challenges select the low factors of
each additive RS monomial. No transpose matrix is needed. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Fold
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.claim
open DriftLab Folding Binary Ironwood.Outer
open Native (foldedValue atPosition)
set_option maxHeartbeats 1100000
set_option maxRecDepth 5800
variable {n m k : ℕ}

private theorem contracted (x : ℕ → F128) (r : Fin k → F128) (a : Cube 7 F128) :
    (∑ b : Bits (k+7), (∏ j, if b j then x j.val else 1) * spread r a b) =
      foldedValue x r a := by
  have low : (∑ b : Bits k, (∏ j, if b j then x j.val else 1) * basis r b) =
      ∏ i, (1 + r i * (1 + x i.val)) := by
    refine (product_basis r (fun i b => if b then x i.val else 1)).trans ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    simp; ring
  rw [foldedValue,← low,← Fintype.sum_equiv (Fin.appendEquiv k 7)
    (fun z => (∏ j, if (Fin.append z.1 z.2 : Bits (k+7)) j then x j.val else 1) *
      spread r a (Fin.append z.1 z.2)) _ (fun _ => rfl),Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [spread_append,Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd]
  ring

variable {s b : Schedule} {K : Type}

theorem encoded (size : s.logN ≤ 64) (fits : s.shape.m ≤ s.logN) (pos : s.Position)
    (r : Fin k → F128) (a : Cube 7 F128) (dim : 0+s.shape.m = k+7) :
    (RS.Additive.code (RS.domain s size) fits).encode (test r a dim Fin.elim0) pos =
      foldedValue (atPosition pos) r a := by
  have factors := Subspace.factor size fits pos
  change Polynomial.eval (RS.domain s size pos)
    (RS.Additive.expand (RS.domain s size) fits (test r a dim Fin.elim0)) = _
  simp only [RS.Additive.expand,LinearMap.coe_mk,AddHom.coe_mk,Polynomial.eval_finsetSum,
    Polynomial.eval_smul,smul_eq_mul,RS.Additive.element,Polynomial.eval_prod,
    apply_ite (Polynomial.eval (RS.domain s size pos)),Polynomial.eval_one,← factors]
  suffices ∀ d (h : 0+d = k+7), (∑ b : Bits d, test r a h Fin.elim0 b *
      (∏ j, if b j then atPosition pos j.val else 1)) = foldedValue (atPosition pos) r a from
    this _ dim
  intro d h
  rw [Nat.zero_add] at h
  subst d
  rw [column_test,← contracted]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem claim_dot (e : Equation F128 m n) (v : Table F128 m n) :
    Equation.dot e.claim.linear v = e.lhs v := by
  have expand : (∑ i, ∑ j, v i j • Equation.basisVector i j) = v := by
    funext b c
    simp [Equation.basisVector,ite_and]
  have h := congrArg e.lhs expand
  simp only [map_sum,map_smul,smul_eq_mul] at h
  change ∑ i, ∑ j, e.lhs (Equation.basisVector i j) * v i j = _
  simpa only [mul_comm] using h

variable {L : Outer.Link F128 s.Position K s.shape b.shape s.queries}

private theorem mix_dot (x : State F128 s.shape 0) (pos : Fin s.queries ↪ s.Position)
    (values : Fin s.queries → F128) (w : Outer.Link.Index x s.queries → F128)
    (v : Table F128 b.shape.m b.shape.depth) :
    Equation.dot ((Outer.Link.batchAt (b := b.shape) L.old.encode L.layout x pos values).mix w).claim.linear v =
      Equation.dot x.ordinary.linear (L.layout.symm v) +
        (∑ i, probeWeights (s := s) w i * Binary.eval (pendingAt x i).point (L.layout.symm v)) +
        ∑ i, queryWeights (s := s) w i * L.old.encode (L.layout.symm v Fin.elim0) (pos i) := by
  rw [claim_dot]
  simp only [Batch.mix,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Outer.Link.Index,Fintype.sum_sum_type,Outer.Link.batchAt,Fin.sum_univ_add,pendingAt,probeWeights,
    Fin.append_left,Fin.append_right,queryWeights,add_assoc]
  rfl

theorem Carried.dot {off x d out y small} (h : Carried (s := s) (b := b) L off x d out y small)
    {rs : List F128} (r : Fin k → F128) (a : Cube 7 F128)
    (path : rs = out.folds.val ++ List.ofFn r)
    (old : 0+s.shape.m = k+7) (next : b.shape.depth+b.shape.m = k+7)
    (reshape : L.layout.symm (test r a next) = test r a old)
    (code : ∀ pos, L.old.encode (test r a old Fin.elim0) pos =
      foldedValue (atPosition pos) r a) :
    rs = d.folds.val ++ List.ofFn r ∧
    ∃ l, out.links.val = d.links.val ++ [l] ∧
      Equation.dot (current y) (test r a next) - probes rs a out =
        Equation.dot x.ordinary.linear (test r a old) - probes rs a d +
        Native.linkTerm k rs a l := by
  obtain ⟨p,answers,pos,v,w,buf,ids,weights,start,_,exit,same,added,links,draw,order⟩ := h
  rw [same] at path
  refine ⟨path,_,links,?_⟩
  have probe := probe_dot r (remaining path) a old exit.all (probeWeights (s := s) w)
  change ((buf.val.zip _).map _).sum = _ at probe
  have drop : rs.drop d.folds.len.val = List.ofFn r := by
    change rs.drop d.folds.val.length = _
    rw [path,List.drop_left]
  rw [start,current_start,mix_dot (L := L),reshape,probes,added,List.map_append,List.sum_append,
    probe,probes,Native.linkTerm_eq (s := s) a small r drop pos order _ draw]
  simp only [code]
  abel

end Ironwood.Verifier.Rust.Fold
