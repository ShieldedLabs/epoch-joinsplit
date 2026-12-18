import Privacy.Readings

/-! One inherited reading, with s the first RS coordinate, is U + s V.
The exit supplies (1-r) U + r V. Their determinant is (1+s)r - s,
which is exactly the public projection check. -/
noncomputable section
namespace Ironwood.Privacy.RS.Query.Fold
open Concrete Offline Ironwood.Coding Ironwood.Commitment.Address DriftLab.Binary
open scoped Classical
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
variable {s : Outer.Schedule} {p : Plan} {w : Masks} {d : ℕ} {c : Claim}
  {i : Fin 13} {v : Fin (recovery i).prefixSize → F}

private def read (f : ℕ → F) (x : Fin d → F) :=
  ∑ b : Bits d, f (index d b).val * ∏ j, if b j then x j else 1

private theorem head (f : ℕ → F) (x : Fin (d+1) → F) :
    read f x = read (fun j => f (2*j)) (Fin.tail x) +
      x 0 * read (fun j => f (2*j+1)) (Fin.tail x) := by
  unfold read
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ => Bool),
    Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  simp [Fin.consEquiv,Fin.prod_univ_succ,Fin.tail_def,cons_index,Finset.mul_sum,mul_left_comm]

private def liftOdd (f : ℕ → F) (j : ℕ) := if j%2 = 0 then f (2*(j/2)+1) else 0

private theorem project (f : ℕ → F) (x : Fin d → F) (r : F) (pos : 0 < d)
    (nz : (1+x ⟨0,pos⟩)*r ≠ x ⟨0,pos⟩)
    (old : read f x = 0) (exit : ∀ j, (1-r)*f (2*j) + r*f (2*j+1) = 0) :
    read (liftOdd f) x = 0 := by
  cases d with
  | zero => omega
  | succ d =>
    rw [head] at old ⊢
    let u := read (fun j => f (2*j)) (Fin.tail x)
    let a := read (fun j => f (2*j+1)) (Fin.tail x)
    have sum : (1-r)*u + r*a = 0 := by
      simp only [u,a,read,Finset.mul_sum,← Finset.sum_add_distrib,← mul_assoc,← add_mul,
        exit,zero_mul,Finset.sum_const_zero]
    have zero : a = 0 := by
      apply (mul_eq_zero.mp (show ((1+x 0)*r - x 0)*a = 0 by
        calc
          _ = (1-r)*u + r*a - (1-r)*(u+x 0*a) := by ring
          _ = 0 := by rw [sum,show u+x 0*a = 0 from old]; ring)).resolve_left
      exact sub_ne_zero.mpr nz
    simpa [liftOdd,a,read] using zero

open Ironwood.Outer.RS.Additive in
private theorem encoded (x : s.Position ↪ F) (fits : s.shape.m ≤ s.logN)
    (f : ℕ → F) (q : s.Position) :
    (code x fits).encode (fun b => f (index _ b).val) q =
      read f (fun j => Polynomial.eval (x q) (factor x fits j)) := by
  change Polynomial.eval (x q) (expand x fits _) = _
  simp only [read,expand,LinearMap.coe_mk,AddHom.coe_mk,Polynomial.eval_finsetSum,
    Polynomial.eval_smul,smul_eq_mul,element,Polynomial.eval_prod,
    apply_ite (Polynomial.eval (x q)),Polynomial.eval_one]

private theorem embed_odd (eq : Equations p c) (h : layerMap p i.val w = layerMap p i.val (change i p v))
    (s : Outer.Schedule) :
    Sender.embed i s (grid i v) = fun j => liftOdd (state p w i.val) (index _ j).val := by
  funext j
  let k := (index _ j).val
  simp only [Sender.embed,LinearMap.pi_apply,liftOdd,odd eq h]
  split_ifs with a b e
  · let t : Fin (recovery i).prefixSize := ⟨k/2,a.2⟩
    change v (addressOf i (((addressOf i).symm t).1,((addressOf i).symm t).2)) = v t
    simp
  all_goals first | rfl | tauto

private structure Vanishes {m : ℕ} (L : Grid i →ₗ[F] (Fin m → F)) (x : Grid i) : Prop where
  apply : ∀ q, L x q = 0

open Ironwood.Outer.RS.Additive in
private theorem inherited_read (eq : Equations p c)
    (h : layerMap p i.val w = layerMap p i.val (change i p v))
    (x : s.Position ↪ F) (fits : s.shape.m ≤ s.logN) (pos : 0 < s.shape.m) (sample : Sample s)
    (sil : Silent ⟨code x fits,sample⟩ p w i.val 1)
    (nz : ∀ q, let a := Polynomial.eval (x (sample q)) (factor x fits ⟨0,pos⟩)
               (1+a)*challenge p i.val ≠ a) :
    Vanishes (Sender.suffix i (code x fits) sample) (grid i v) := by
  constructor
  intro q
  change (code x fits).encode (Sender.embed i s (grid i v)) (sample q) = 0
  rw [embed_odd eq h,encoded]
  apply project _ _ _ pos (nz q)
  · rw [← encoded]
    have e : (fun b => state p w i.val (index s.shape.m b).val) = slice s p w i.val 1 0 := by
      funext b
      simp [slice]
    rw [e]
    exact sil 0 (by decide) q
  · intro j
    change state p w i.val = state p (change i p v) i.val at h
    rw [h]
    exact vanishes i v eq (Nat.lt_succ_self _) j

variable {o : Sender} {z : Draws OOD.count}

theorem old_zero (pass : o.Pass c z) (op : Opened (o.plan c z) w)
    (h : layerMap (o.plan c z) i.val w = layerMap (o.plan c z) i.val (change i (o.plan c z) v)) :
    o.old i (grid i v) = 0 := by
  suffices hv : Vanishes (o.old i) (grid i v) from funext hv.apply
  by_cases hb : i = 4 ∨ i = 8
  swap
  · constructor
    intro q
    push Not at hb
    have := q.isLt
    simp only [inherited,ite_eq_right (show i.val ≠ 4 from fun e => hb.1 (Fin.ext e)),
      ite_eq_right (show i.val ≠ 8 from fun e => hb.2 (Fin.ext e))] at this
    omega
  rcases hb with rfl | rfl
  · rw [show o.old 4 = Sender.suffix 4 Outer.RS.primary o.samples.1 from rfl]
    have e := inherited_read (o.equations c pass) h (Outer.RS.domain S₁ (by decide))
      (by decide) (by decide) o.samples.1 op.first.down.down.down.down pass.middle
    exact e
  · rw [show o.old 8 = Sender.suffix 8 Outer.RS.secondary o.samples.2.1 from rfl]
    have e := inherited_read (o.equations c pass) h (Outer.RS.domain S₂ (by decide))
      (by decide) (by decide) o.samples.2.1 op.second.down.down.down.down pass.last
    exact e

end Ironwood.Privacy.RS.Query.Fold

namespace Ironwood.Privacy.RS.Query
open Concrete Fold

/-- Match each of the solver's direct readings to the view or a reserved
coefficient. The preceding stage contributes only at the two boundaries. -/
theorem Sender.localZero (o : Sender) (c : Claim) {z : Draws OOD.count} (pass : o.Pass c z) :
    LocalZero (o.fold pass.positions) (o.plan c z) := by
  intro w view tails i v h
  have op := opened view
  funext j
  rcases j with ⟨l,q⟩ | q | ⟨l,k⟩
  · exact congrFun (congrFun (new_zero pass op h) l) q
  · exact congrFun (old_zero pass op h) q
  · exact tail_zero pass tails h l k

end Ironwood.Privacy.RS.Query
