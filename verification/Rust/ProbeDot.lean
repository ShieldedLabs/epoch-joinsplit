import Rust.Adjoint

/-! The equality product computed by a stored probe is the value of
its linear functional on the word pulled back through the remaining folds. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Fold
open epoch_joinsplit epoch_joinsplit.field.gf128 DriftLab Binary Native
set_option maxHeartbeats 800000
variable {k m n t : ℕ}

theorem product_basis (r : Fin k → F128) (f : Fin k → Bool → F128) :
    (∑ b, (∏ i, f i (b i)) * basis r b) =
      ∏ i, (f i true * r i + f i false * (1 + r i)) := by
  have eq := Fintype.prod_sum (κ := fun _ => Bool)
    (fun i b => f i b * (if b then r i else 1 - r i))
  simp only [basis,← Finset.prod_mul_distrib]
  rw [← eq]
  simp [CharTwo.sub_eq_add]

private theorem pair (p r : Fin k → F128) :
    (∑ b, basis p b * basis r b) = ∏ i, (1 + p i + r i) := by
  refine (product_basis r (fun i b => if b then p i else 1-p i)).trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  calc
    _ = (p i * r i + p i * r i) + (1 + p i + r i) := by simp [CharTwo.sub_eq_add]; ring
    _ = _ := by rw [CharTwo.add_self_eq_zero,zero_add]

private theorem basis_append (p : Fin n → F128) (q : Fin m → F128) (i : Bits n) (j : Bits m) :
    basis (Fin.append p q) (Fin.append i j) = basis p i * basis q j := by
  simp [basis,Fin.prod_univ_add]

private theorem full (p : Fin (k+7) → F128) (r : Fin k → F128) (a : Cube 7 F128) :
    (∑ b, basis p b * spread r a b) =
      probeScale ((List.ofFn p).take k) (List.ofFn r) *
        ∑ j, basis (probePoint ((List.ofFn p).drop k)) j * a j := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (Fin.appendEquiv k 7).surjective p
  have scale : probeScale (List.ofFn u) (List.ofFn r) = ∏ i, (1 + u i + r i) := by
    rw [probeScale,← List.prod_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  have point : probePoint (List.ofFn v) = v := by funext i; simp only [probePoint,List.getElem?_ofFn,Fin.isLt,dite_eq_left,Option.getD_some]
  have pack : List.ofFn (Fin.append u v) = List.ofFn u ++ List.ofFn v := by
    rw [List.ofFn_add]; simp
  have size : (List.ofFn u).length = k := List.length_ofFn
  change (∑ b, basis (Fin.append u v) b * spread r a b) =
    probeScale ((List.ofFn (Fin.append u v)).take k) (List.ofFn r) *
      ∑ j, basis (probePoint ((List.ofFn (Fin.append u v)).drop k)) j * a j
  rw [pack,List.take_left' size,List.drop_left' size,scale,point,← pair,
    ← Fintype.sum_equiv (Fin.appendEquiv k 7)
      (fun x => basis (Fin.append u v) (Fin.append x.1 x.2) * spread r a (Fin.append x.1 x.2))
      _ (fun _ => rfl),Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum,basis_append,spread_append,mul_assoc,mul_left_comm,mul_comm]

private theorem regroup {d : ℕ} (dim : d = k+7) (p : Fin d → F128)
    (r : Fin k → F128) (a : Cube 7 F128) :
    (∑ b, basis p b * spread r a (b ∘ Fin.cast dim.symm)) =
      probeScale ((List.ofFn p).take k) (List.ofFn r) *
        ∑ j, basis (probePoint ((List.ofFn p).drop k)) j * a j := by
  subst d
  exact full p r a

private theorem single {rs : List F128} (r : Fin k → F128)
    (suffix : rs.drop (rs.length-k) = List.ofFn r) (a : Cube 7 F128) (dim : n+m = k+7)
    (w : F128) {e : outer.probes.Evaluation} {p : Evaluation F128 m n} (pack : Packed e p) :
    probeTerm rs a (e,w) = w * Binary.eval p.point (test r a dim) := by
  have order : Wire.coordinates p.point = List.ofFn (Fin.append p.point.1 p.point.2) := by
    rw [List.ofFn_add]; simp [Wire.coordinates]
  have len : e.point.val.length - 7 = k := by rw [pack.1,order,List.length_ofFn]; omega
  simp only [probeTerm,len,suffix,mul_assoc]
  rw [pack.1,order]
  rw [← regroup dim,← Fintype.sum_equiv (Fin.appendEquiv n m)
    (fun x => basis (Fin.append p.point.1 p.point.2) (Fin.append x.1 x.2) *
      spread r a (Fin.append x.1 x.2 ∘ Fin.cast dim.symm))
    _ (fun _ => rfl),Fintype.sum_prod_type]
  simp only [basis_append,Binary.eval,Binary.weight,test]

theorem probe_dot {rs : List F128} (r : Fin k → F128)
    (suffix : rs.drop (rs.length-k) = List.ofFn r) (a : Cube 7 F128) (dim : n+m = k+7)
    {v : Aeneas.Std.Slice outer.probes.Evaluation} {p : Fin t → Evaluation F128 m n}
    (pack : All v p) (w : Fin t → F128) :
    ((v.val.zip (List.ofFn w)).map (probeTerm rs a)).sum =
      ∑ i, w i * Binary.eval (p i).point (test r a dim) := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [pack.1]
  intro i hi hg
  rw [List.length_ofFn] at hg
  obtain ⟨e,get,ok⟩ := pack.2 ⟨i,hg⟩
  rw [List.getElem?_eq_getElem (show i < v.val.length by rw [pack.1]; exact hg),
    Option.some.injEq] at get
  rw [List.getElem_map,List.getElem_zip,get,List.getElem_ofFn,List.getElem_ofFn]
  exact single r suffix a dim _ ok

end Ironwood.Verifier.Rust.Fold
