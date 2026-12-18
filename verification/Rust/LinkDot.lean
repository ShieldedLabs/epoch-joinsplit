import Rust.ChainDot

/-! The two retained links pay for the authenticated positions in
the batched equations. The challenges select the low factors of
each additive RS monomial. No transpose matrix is needed. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Fold
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.claim
open Drift Folding Binary Ironwood.Outer
open Native (foldedValue atPosition)
open Ironwood.Inner Ironwood.Verifier.Arithmetic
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

private theorem prefix_coeff (x : ℕ → GF64) {d j : ℕ} (depth : 6 ≤ d) (lo : j < 64) :
    Native.Monomials.coeff x d j = Native.Monomials.coeff x 6 j := by
  induction d,depth using Nat.le_induction with
  | base => rfl
  | succ d h ih =>
    have small : j < 2^d := lt_of_lt_of_le lo (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    rwa [Native.Monomials.coeff,ite_eq_left small]

private theorem read_spread (r : Fin k → F128) (a : Cube 7 F128) (b : Bits (k+7)) :
    Native.pulledAt k (List.ofFn r) a (Drift.Coding.index _ b).val = spread r a b := by
  obtain ⟨⟨i,j⟩,rfl⟩ := (Fin.appendEquiv k 7).surjective b
  change Native.pulledAt _ _ _ (Drift.Coding.index _ (Fin.append i j)).val =
    spread r a (Fin.append i j)
  have address := Drift.Address.append i j
  simp only [Drift.Address.flat,pow_zero,mul_one,
    show (Drift.Coding.index 0 Fin.elim0).val = 0 by simp,add_zero] at address
  have lt := (Drift.Coding.index k i).isLt
  rw [Native.pulledAt,address,spread_append,Nat.mul_comm (Drift.Coding.index 7 j).val,Nat.mul_add_mod,Nat.mod_eq_of_lt lt,
    Nat.mul_add_div (Nat.two_pow_pos k),Nat.div_eq_of_lt lt,add_zero,Native.Equality.basis_eq]
  have get {n} (f : Fin n → F128) (b : Fin n) : Native.lookup (List.ofFn f) b.val = f b := by
    simp [Native.lookup]
  simp only [get,Function.comp_apply,Equiv.symm_apply_apply]

private theorem correction_at (t : Shear.Taps s) (size : s.logN ≤ 64)
    (fits : s.shape.m ≤ s.logN) (cap : s.queries ≤ 64) (pos : s.Position)
    (r : Fin k → F128) (a : Cube 7 F128) (dim : 0+s.shape.m = k+7)
    (small : s.logN < 32) :
    (RS.Additive.code (RS.domain s size) fits).encode
      (Shear.correction t (test r a dim Fin.elim0)) pos =
    ∑ i : Fin s.queries, Native.factor (Positions.index small pos) i.val *
      Native.pulledAt k (List.ofFn r) a (t.atQuery i).val := by
  have factors := Subspace.factor size fits pos
  have depth : 6 ≤ s.shape.m := by omega
  have high (i : Fin s.queries) :
      test r a dim Fin.elim0 ((Drift.Coding.index _).symm (t.atQuery i)) =
        Native.pulledAt k (List.ofFn r) a (t.atQuery i).val := by
    suffices ∀ d (h : 0+d = k+7) (j : Fin (2^d)),
        test r a h Fin.elim0 ((Drift.Coding.index d).symm j) =
          Native.pulledAt k (List.ofFn r) a j.val from this _ dim _
    intro d h j
    rw [Nat.zero_add] at h
    subst d
    rw [column_test,← read_spread,Equiv.apply_symm_apply]
  change Polynomial.eval (RS.domain s size pos)
    (RS.Additive.expand (RS.domain s size) fits (Shear.correction t (test r a dim Fin.elim0))) = _
  simp only [RS.Additive.expand,LinearMap.coe_mk,AddHom.coe_mk,Polynomial.eval_finsetSum,
    Polynomial.eval_smul,smul_eq_mul,RS.Additive.element,Polynomial.eval_prod,
    apply_ite (Polynomial.eval (RS.domain s size pos)),Polynomial.eval_one,← factors]
  have bound : s.queries ≤ 2^s.shape.m :=
    le_trans cap (Nat.pow_le_pow_right (by decide : 0 < 2) depth)
  rw [← (Drift.Coding.index s.shape.m).symm.sum_comp]
  let e : Fin s.queries ↪ Fin (2^s.shape.m) := Fin.castLEEmb bound
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro j outside
    have ge : ¬j.val < s.queries := fun lt => outside ⟨⟨_,lt⟩,Fin.ext rfl⟩
    simp [Shear.correction,ge]
  intro i
  have low : (e i).val < s.queries := i.isLt
  rw [Shear.correction]
  simp only [Equiv.apply_symm_apply,dite_eq_left low,high]
  rw [mul_comm]
  congr 1
  let x := fun j => Subspace.value j (evalWord pos.val)
  have coeff := Native.Monomials.product x ((Drift.Coding.index _).symm (e i))
  rw [Equiv.apply_symm_apply,prefix_coeff x depth (low.trans_le cap)] at coeff
  change algebraMap GF64 GF128 (Native.Monomials.coeff x 6 (e i).val) = _
  rw [coeff,map_prod]
  simp [x,apply_ite]

def shearedValue (t : Shear.Taps s) (scalar : F128) (r : Fin k → F128)
    (a : Cube 7 F128) (small : s.logN < 32) (pos : s.Position) :=
  foldedValue (atPosition pos) r a + scalar *
    ∑ i : Fin s.queries, Native.factor (Positions.index small pos) i.val *
      Native.pulledAt k (List.ofFn r) a (t.atQuery i).val

theorem sheared (t : Shear.Taps s) (scalar : F128) (size : s.logN ≤ 64)
    (fits : s.shape.m ≤ s.logN) (cap : s.queries ≤ 64) (pos : s.Position)
    (r : Fin k → F128) (a : Cube 7 F128) (dim : 0+s.shape.m = k+7)
    (small : s.logN < 32) :
    (Shear.code t scalar (RS.Additive.code (RS.domain s size) fits)).encode
      (test r a dim Fin.elim0) pos = shearedValue t scalar r a small pos := by
  rw [Shear.encode_apply,Shear.shear,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    encoded size fits pos r a dim,correction_at t size fits cap pos r a dim small]
  rfl

theorem link_total {rs : List F128} {l : Link} (t : Shear.Taps s) (scalar : F128)
    (a : Cube 7 F128) (small : s.logN < 32)
    (r : Fin k → F128) (folds : rs.drop l.depth.val = List.ofFn r)
    (p : Fin s.queries → s.Position)
    (order : l.positions.val = List.ofFn fun j => Positions.index small (p j))
    (w : Fin s.queries → F128)
    (draw : l.weights.val.drop l.split.val = List.ofFn w) :
    Native.linkTerm k t scalar rs a l = ∑ i, w i * shearedValue t scalar r a small (p i) := by
  have low (j : ℕ) : Native.lowSum l.positions.val (l.weights.val.drop l.split.val) j =
      ∑ i, w i * Native.factor (Positions.index small (p i)) j := by
    rw [Native.lowSum,order,draw,← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    intro i hi hj
    rw [List.getElem_zipWith,List.getElem_ofFn,List.getElem_ofFn,List.getElem_ofFn]
  rw [Native.linkTerm,Native.baseTerm_eq (s := s) a small r folds p order w draw,
    Native.adjustment,folds]
  simp only [shearedValue,mul_add,Finset.sum_add_distrib,low,Finset.mul_sum,Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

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
    (t : Shear.Taps s) (scalar : F128)
    (code : ∀ pos, L.old.encode (test r a old Fin.elim0) pos =
      shearedValue t scalar r a small pos) :
    rs = d.folds.val ++ List.ofFn r ∧
    ∃ l, out.links.val = d.links.val ++ [l] ∧
      Equation.dot (current y) (test r a next) - probes rs a out =
        Equation.dot x.ordinary.linear (test r a old) - probes rs a d +
        Native.linkTerm k t scalar rs a l := by
  obtain ⟨p,answers,pos,v,w,buf,ids,weights,start,_,exit,same,added,links,draw,order⟩ := h
  rw [same] at path
  refine ⟨path,_,links,?_⟩
  have probe := probe_dot r (remaining path) a old exit.all (probeWeights (s := s) w)
  change ((buf.val.zip _).map _).sum = _ at probe
  have drop : rs.drop d.folds.len.val = List.ofFn r := by
    change rs.drop d.folds.val.length = _
    rw [path,List.drop_left]
  rw [start,current_start,mix_dot (L := L),reshape,probes,added,List.map_append,List.sum_append,
    probe,probes,link_total t scalar a small r drop pos order _ draw]
  simp only [code]
  abel

end Ironwood.Verifier.Rust.Fold
