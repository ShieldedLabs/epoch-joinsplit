module
public import Rust.Leaf.Funs
public import Ironwood.Verifier.Frontier

@[expose] public section
namespace Ironwood.Verifier.Rust.Authentication
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.commitment.merkle.frontier
open Ironwood.Verifier.Frontier
set_option maxHeartbeats 1200000

variable {D C : Type}
abbrev Buffer (D : Type) := Slice (Usize × D)

def view (buf : Buffer D) (active : Nat) : List (Node D) :=
  (buf.val.take active).map fun p => (p.1.val,p.2)

private theorem cons_view (buf : Buffer D) {n i : Nat}
    (size : n ≤ buf.val.length) (lt : i < n) :
    (view buf n).drop i = (buf.val[i].1.val,buf.val[i].2) :: (view buf n).drop (i+1) := by
  rw [List.drop_eq_getElem_cons (show i < (view buf n).length by simp [view,lt]; omega)]
  simp [view]

private theorem no_pair {i : Nat} {x : D} {xs : List (Node D)}
    (h : ¬paired i xs) (ss : Slice D) (k : Usize) (bound : k.val ≤ ss.val.length) :
    layer ((i,x)::xs) (ss.val.drop k.val) =
      if hk : k = ss.len then none else
        emit (if i % 2 = 0 then (i/2,x,ss.val[k.val]'(by scalar_tac))
          else (i/2,ss.val[k.val]'(by scalar_tac),x)) (layer xs (ss.val.drop (k.val+1))) := by
  rw [layer.eq_def]; simp only [h,↓reduceDIte]
  by_cases hk : k = ss.len
  · subst k; simp
  · rw [List.drop_eq_getElem_cons (show k.val < ss.val.length by scalar_tac), dite_eq_right hk]

variable (copyD : core.marker.Copy D)

private theorem consume (buf : Buffer D) (n i : Usize) (ss : Slice D) (k : Usize)
    (size : n.val ≤ buf.val.length) (lt : i.val < n.val) (bound : k.val ≤ ss.val.length) :
    children buf n i ss k ⦃ out =>
      let rest := fun j u => layer ((view buf n.val).drop j) (ss.val.drop u)
      match out with
      | none => rest i.val k.val = none
      | some (l,r,j,u) => i.val < j.val ∧ j.val ≤ n.val ∧ u.val ≤ ss.val.length ∧
          rest i.val k.val = emit (buf.val[i.val].1.val/2,l,r) (rest j.val u.val) ⦄ := by
  unfold children
  step
  rcases p with ⟨idx,d⟩
  step as ⟨next,hn⟩
  step as ⟨bit,hb⟩
  rw [cons_view buf size lt, ← p_post]
  dsimp only
  by_cases even : bit = 0#usize
  · have ev : idx.val % 2 = 0 := by scalar_tac
    rw [ite_eq_left even]
    split
    · rename_i more
      have mv : next.val < n.val := more
      have add : idx.val + 1 ≤ Usize.max := by
        have le : idx.val ≤ Usize.max := by scalar_tac
        rcases Usize.bounds_eq with h|h <;> simp only [U32.max_eq,U64.max_eq] at h <;> omega
      step
      step
      have tail : (view buf n.val).drop (i.val+1) =
          (i1.val,t) :: (view buf n.val).drop (next.val+1) := by
        rw [← hn,cons_view buf size mv,← i1_post]
      split
      · rename_i pair
        step*
        refine ⟨by omega,by omega,bound,?_⟩
        rw [tail,layer.eq_def]
        simp [paired,ev,pair,i2_post,i3_post]
      · rename_i apart
        have np : ¬ paired idx.val ((view buf n.val).drop (i.val+1)) := by
          simp [paired,tail,ev]
          exact fun eq => apart (UScalar.eq_of_val_eq (eq.trans i2_post.symm))
        rw [no_pair np ss k bound]
        split
        · simp_all
        · step*
    · rename_i last
      have np : ¬paired idx.val ((view buf n.val).drop (i.val+1)) := by
        have h : n.val ≤ next.val := le_of_not_gt last
        rw [List.drop_eq_nil_iff.mpr (by simp [view]; omega)]
        simp [paired]
      rw [no_pair np ss k bound]
      split
      · simp_all
      · step*
  · have ev : idx.val % 2 ≠ 0 := by scalar_tac
    have np : ¬paired idx.val ((view buf n.val).drop (i.val+1)) := fun p => ev p.1
    rw [ite_eq_right even,no_pair np ss k bound]
    split
    · simp_all
    · step*

private theorem written (buf : Buffer D) (w : Usize) (x : Usize × D)
    (lt : w.val < buf.val.length) :
    view (buf.set w x) (w.val+1) = view buf w.val ++ [(x.1.val,x.2)] := by
  unfold view
  rw [Slice.set_val_eq,List.take_succ_eq_append_getElem (by simpa using lt),
    List.take_set_of_le (le_refl _),List.getElem_set_self,List.map_append]
  rfl

private theorem unread (buf : Buffer D) (w : Usize) (x : Usize × D)
    (n j : Nat) (lt : w.val < j) :
    (view (buf.set w x) n).drop j = (view buf n).drop j := by
  simp only [view,Slice.set_val_eq,← List.map_drop,List.take_set,List.drop_set_of_lt lt]

variable (fnInst : core.ops.function.Fn C (D × D) D) (copyC : core.marker.Copy C)
  (f : C) (hash : D → D → D) (law : ∀ a b, fnInst.call f (a,b) = ok (hash a b))

/-- A completed prefix followed by the parents of the unread suffix.
Failures discard the partial prefix, just as the caller discards the buffer. -/
private def joined (done : List (Node D)) (result : Option (List (Pair D) × List D)) :=
  result.map fun (ps,ss) => (done ++ ps.map (merge hash),ss)

private theorem push (done : List (Node D)) (p : Pair D) (result : Option (List (Pair D) × List D)) :
    joined hash done (emit p result) = joined hash (done ++ [merge hash p]) result := by
  cases result <;> simp [joined,emit]

include law in
private theorem level_eq (buf : Buffer D) (n : Usize) (ss : Slice D) (k : Usize)
    (size : n.val ≤ buf.val.length) (bound : k.val ≤ ss.val.length) :
    level fnInst buf n ss k f ⦃ out =>
      let expected := joined hash [] (layer (view buf n.val) (ss.val.drop k.val))
      match out.1 with
      | none => expected = none
      | some (a,u) => a.val ≤ out.2.val.length ∧ u.val ≤ ss.val.length ∧
          expected = some (view out.2 a.val, ss.val.drop u.val) ⦄ := by
  unfold level level_loop
  apply loop.spec_decr_nat (fun p => n.val - p.2.2.1.val) (fun p =>
    n.val ≤ p.1.val.length ∧ p.2.1.val ≤ ss.val.length ∧
    p.2.2.2.val ≤ p.2.2.1.val ∧ p.2.2.1.val ≤ n.val ∧
    joined hash [] (layer (view buf n.val) (ss.val.drop k.val)) =
      joined hash (view p.1 p.2.2.2.val)
        (layer ((view p.1 n.val).drop p.2.2.1.val) (ss.val.drop p.2.1.val)))
  · rintro ⟨v,u,i,w⟩ ⟨sz,bd,wi,le,inv⟩
    dsimp only at *
    simp only [level_loop.body]
    split
    · rename_i lt
      step
      step with consume v n i ss u sz lt bd
      rcases o with _ | ⟨l,r,j,t⟩
      · dsimp only at o_post
        rw [o_post] at inv
        simpa [joined] using inv
      · obtain ⟨ij,jn,ts,h⟩ := o_post
        simp only [law]
        step
        step
        -- Closing the temporary mutable borrow returns the original buffer.
        have same : index_mut_back p = v := by
          rw [index_mut_back_post,p_post]
          apply Slice.ext
          simp [Slice.set_val_eq]
        rw [same]
        step*
        refine ⟨by simpa [s_post] using sz, ts,by omega,jn,?_,by omega⟩
        rw [inv,h,push,s_post,written1_post,written _ _ _ (by omega),
          unread _ _ _ _ _ (by omega),← index_post,r_post]
        rfl
    · rename_i ge
      have hi : n.val ≤ i.val := le_of_not_gt ge
      have empty : (view v n.val).drop i.val = [] := List.drop_eq_nil_iff.mpr (by simp [view]; omega)
      rw [empty,show layer [] (ss.val.drop u.val) = some ([],ss.val.drop u.val) by rw [layer.eq_def]] at inv
      simp only [WP.spec_ok]
      exact ⟨by omega,bd,by simpa [joined] using inv⟩
  · simp [view,size,bound]

private theorem finish (xs : List (Node D)) (ss : List D) (d : D) :
    Frontier.parse hash 0 xs ss = some (d,ss) ↔ xs = [(0,d)] := by
  rw [Frontier.parse.eq_def]
  split <;> simp_all

private theorem advance (xs : List (Node D)) (ss : List D) (h : Nat) :
    Frontier.parse hash (h+1) xs ss =
      (joined hash [] (layer xs ss)).bind fun p => Frontier.parse hash h p.1 p.2 := by
  rw [Frontier.parse.eq_def]
  dsimp only
  cases layer xs ss <;> rfl

include law in
/-- Total correctness for arbitrary buffers and sibling slices. No ordering
or range hypothesis is needed for agreement with the executable model. -/
theorem prefix_eq (buf : Buffer D) (levels : Usize) (ss : Slice D) :
    epoch_joinsplit.commitment.merkle.frontier.prefix copyD fnInst copyC buf levels ss f
      ⦃ out => let result := Frontier.parse hash levels.val (view buf buf.val.length) ss.val
        match out.1 with
        | none => result = none
        | some (d,k) => k.val ≤ ss.val.length ∧ result = some (d,ss.val.drop k.val) ⦄ := by
  unfold epoch_joinsplit.commitment.merkle.frontier.prefix prefix_loop
  apply loop.spec_decr_nat (fun p => levels.val - p.2.2.2.val) (fun p =>
    p.2.1.val ≤ p.1.val.length ∧ p.2.2.1.val ≤ ss.val.length ∧ p.2.2.2.val ≤ levels.val ∧
    Frontier.parse hash levels.val (view buf buf.val.length) ss.val =
      Frontier.parse hash (levels.val - p.2.2.2.val) (view p.1 p.2.1.val) (ss.val.drop p.2.2.1.val))
  · rintro ⟨v,n,k,h⟩ ⟨size,bound,le,inv⟩
    dsimp only at *
    simp only [prefix_loop.body]
    split
    · rename_i lt
      have hh : h.val < levels.val := lt
      rw [show levels.val - h.val = levels.val - (h.val+1) + 1 by omega,advance] at inv
      step with level_eq fnInst f hash law v n ss k size bound
      rcases o with _ | ⟨a,u⟩
      · dsimp only at o_post
        rw [o_post] at inv
        simpa using inv
      · obtain ⟨sz,bd,eq⟩ := o_post
        rw [eq] at inv
        step*
        exact ⟨sz,bd,by omega,by rw [height1_post]; exact inv,by omega⟩
    · rename_i ge
      have he : levels.val ≤ h.val := le_of_not_gt ge
      rw [Nat.sub_eq_zero_of_le he] at inv
      rw [inv]
      have reject : (∀ d, view v n.val ≠ [(0,d)]) →
          Frontier.parse hash 0 (view v n.val) (ss.val.drop k.val) = none := by
        intro bad
        rw [Frontier.parse.eq_def]
        split <;> simp_all
      split
      · rename_i one
        have len : n.val = 1 := by scalar_tac
        step
        have xs : view v n.val = [(i.val,t)] := by
          have eq := cons_view v size (show 0 < n.val by omega)
          simpa [← i_post, show (view v n.val).drop 1 = [] from
            List.drop_eq_nil_iff.mpr (by simp [view,len])] using eq
        split
        · rename_i zero
          simp only [WP.spec_ok]
          exact ⟨bound,(finish ..).mpr (by simp [xs,zero])⟩
        · rename_i nz
          simp only [WP.spec_ok]
          apply reject
          intro d hd
          simp [xs] at hd
          exact nz (by scalar_tac)
      · rename_i ne
        simp only [WP.spec_ok]
        apply reject
        intro d hd
        have len := congrArg List.length hd
        simp [view,min_eq_left size] at len
        exact ne (by scalar_tac)
  · simp [Slice.len]

include law in
theorem refines (buf : Buffer D) (levels : Usize) (ss : Slice D) :
    epoch_joinsplit.commitment.merkle.frontier.root copyD fnInst copyC buf levels ss f
      ⦃ out => out.1 = Frontier.root hash levels.val (view buf buf.val.length) ss.val ⦄ := by
  unfold epoch_joinsplit.commitment.merkle.frontier.root
  have reject : (∀ d, Frontier.parse hash levels.val (view buf buf.val.length) ss.val ≠ some (d,[])) →
      none = Frontier.root hash levels.val (view buf buf.val.length) ss.val := by
    intro bad
    cases e : Frontier.root hash levels.val (view buf buf.val.length) ss.val with
    | none => rfl
    | some d => exact (bad d ((exact_iff ..).mp e)).elim
  step with prefix_eq copyD fnInst copyC f hash law buf levels ss
  rcases o with _ | ⟨d,u⟩
  · dsimp only at o_post
    simp only [WP.spec_ok]
    exact reject (by simp [o_post])
  · obtain ⟨bd,eq⟩ := o_post
    change (if u = ss.len then ok (some d,nodes1) else ok (none,nodes1)) ⦃ out =>
      out.1 = Frontier.root hash levels.val (view buf buf.val.length) ss.val ⦄
    by_cases used : u = ss.len
    · simp only [ite_eq_left used,WP.spec_ok]
      symm
      apply (exact_iff ..).mpr
      simpa [used] using eq
    · simp only [ite_eq_right used,WP.spec_ok]
      apply reject
      intro x h
      rw [eq] at h
      have le := List.drop_eq_nil_iff.mp (Prod.mk.inj (Option.some.inj h)).2
      exact used (by scalar_tac)

end Ironwood.Verifier.Rust.Authentication
