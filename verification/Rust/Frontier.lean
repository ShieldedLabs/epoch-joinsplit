import Rust.MerkleParent

/-! The in-place sparse frontier consumes one sibling exactly when the
other child is absent. Each merge queries the shared compression oracle. -/
noncomputable section
namespace Ironwood.Verifier.Rust.OuterMerkle

open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit epoch_joinsplit.compression epoch_joinsplit.codec
open epoch_joinsplit.commitment.merkle epoch_joinsplit.commitment.merkle.blake3
open epoch_joinsplit.commitment.merkle.frontier
open DriftLab Binary
open Ironwood.Security (Game Key Digest)
open Ironwood.Boundary Ironwood.Boundary.Simulator Ironwood.Boundary.Simulator.Flow
open Ironwood.Inner (GF128)
open Ironwood.Verifier.Frontier

set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
theorem each_append_play {I X : Type} (f : Channel.Table) (call : I → Game X)
    (xs : List I) (i : I) (l₀ l₁ l₂ : Speculation.RawLog) (ys : List X) (y : X)
    (h₁ : Ironwood.Table.play f (Raw.program (Tree.each call xs)) l₀ = (l₁, ys))
    (h₂ : Ironwood.Table.play f (Raw.program (call i)) l₁ = (l₂, y)) :
    Ironwood.Table.play f (Raw.program (Tree.each call (xs ++ [i]))) l₀ = (l₂, ys ++ [y]) := by
  induction xs generalizing l₀ ys with
  | nil =>
    simp only [Tree.each, Table.play, Raw.program] at h₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
    simp only [List.nil_append, Tree.each]
    rw [Front.chain_play, h₂]
    rfl
  | cons a xs ih =>
    simp only [Tree.each] at h₁
    rw [Front.chain_play] at h₁
    obtain ⟨l_a, z, ha⟩ : ∃ l_a z, Ironwood.Table.play f (Raw.program (call a)) l₀ = (l_a, z) :=
      ⟨_, _, rfl⟩
    rw [ha] at h₁
    dsimp only at h₁
    rw [Front.chain_play] at h₁
    obtain ⟨l_xs, zs, hxs⟩ :
        ∃ l_xs zs, Ironwood.Table.play f (Raw.program (Tree.each call xs)) l_a = (l_xs, zs) :=
      ⟨_, _, rfl⟩
    rw [hxs] at h₁
    dsimp only [Table.play, Raw.program] at h₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
    simp only [List.cons_append, Tree.each]
    rw [Front.chain_play, ha]
    dsimp only
    rw [Front.chain_play, ih l_a zs hxs]
    rfl

def dview (buf : Slice (Usize × Aeneas.Std.Array U8 32#usize)) (active : ℕ) :
    List (Node Digest) :=
  (buf.val.take active).map fun p => (p.1.val, toDigest p.2)
theorem cons_dview (buf : Slice (Usize × Aeneas.Std.Array U8 32#usize)) {n i : ℕ}
    (size : n ≤ buf.val.length) (lt : i < n) :
    (dview buf n).drop i = (buf.val[i].1.val, toDigest buf.val[i].2) :: (dview buf n).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (show i < (dview buf n).length by simp [dview, lt]; omega)]
  simp [dview]

private theorem dview_written (buf : Slice (Usize × Aeneas.Std.Array U8 32#usize))
    (w : Usize) (x : Usize × Aeneas.Std.Array U8 32#usize) (lt : w.val < buf.val.length) :
    dview (buf.set w x) (w.val + 1) = dview buf w.val ++ [(x.1.val, toDigest x.2)] := by
  unfold dview
  rw [Slice.set_val_eq, List.take_succ_eq_append_getElem (by simpa using lt),
    List.take_set_of_le (le_refl _), List.getElem_set_self, List.map_append]
  rfl

private theorem dview_unread (buf : Slice (Usize × Aeneas.Std.Array U8 32#usize))
    (w : Usize) (x : Usize × Aeneas.Std.Array U8 32#usize) (n j : ℕ) (lt : w.val < j) :
    (dview (buf.set w x) n).drop j = (dview buf n).drop j := by
  simp only [dview, Slice.set_val_eq, ← List.map_drop, List.take_set, List.drop_set_of_lt lt]

private theorem no_pair_plan {i : ℕ} {x : Digest} {xs : List (Node Digest)}
    (h : ¬paired i xs) (ss : Slice (Aeneas.Std.Array U8 32#usize)) (k : Usize)
    (bound : k.val ≤ ss.val.length) :
    Tree.plan ((i, x) :: xs) ((ss.val.drop k.val).map toDigest) =
      if hk : k = ss.len then ([], none)
      else
        Tree.push (if i % 2 = 0 then (i / 2, x, toDigest (ss.val[k.val]'(by scalar_tac)))
          else (i / 2, toDigest (ss.val[k.val]'(by scalar_tac)), x))
          (Tree.plan xs ((ss.val.drop (k.val + 1)).map toDigest)) := by
  rw [Tree.plan.eq_def]
  simp only [h, ↓reduceDIte]
  by_cases hk : k = ss.len
  · subst k; simp
  · rw [List.drop_eq_getElem_cons (show k.val < ss.val.length by scalar_tac),
      List.map_cons, dite_eq_right hk]

private theorem children_plan_eq (buf : Slice (Usize × Aeneas.Std.Array U8 32#usize))
    (n i : Usize) (ss : Slice (Aeneas.Std.Array U8 32#usize)) (k : Usize)
    (size : n.val ≤ buf.val.length) (lt : i.val < n.val) (bound : k.val ≤ ss.val.length) :
    epoch_joinsplit.commitment.merkle.frontier.children buf n i ss k ⦃ out =>
      let rest := fun j u => Tree.plan ((dview buf n.val).drop j) ((ss.val.drop u).map toDigest)
      Option.elim out (rest i.val k.val = ([], none)) (fun q =>
        let (l, r, j, u) := q
        i.val < j.val ∧ j.val ≤ n.val ∧ k.val ≤ u.val ∧ u.val ≤ ss.val.length ∧
          rest i.val k.val =
            Tree.push (buf.val[i.val].1.val / 2, toDigest l, toDigest r) (rest j.val u.val)) ⦄ := by
  unfold epoch_joinsplit.commitment.merkle.frontier.children
  step
  rcases p with ⟨idx, d⟩
  step as ⟨next, hn⟩
  step as ⟨bit, hb⟩
  rw [cons_dview buf size lt, ← p_post]
  dsimp only
  by_cases even : bit = 0#usize
  · have ev : idx.val % 2 = 0 := by scalar_tac
    rw [ite_eq_left even]
    split
    · rename_i more
      have mv : next.val < n.val := more
      have add : idx.val + 1 ≤ Usize.max := by
        have le : idx.val ≤ Usize.max := by scalar_tac
        rcases Usize.bounds_eq with h | h <;> simp only [U32.max_eq, U64.max_eq] at h <;> omega
      step
      step
      have tail : (dview buf n.val).drop (i.val + 1) =
          (i1.val, toDigest t) :: (dview buf n.val).drop (next.val + 1) := by
        rw [← hn, cons_dview buf size mv, ← i1_post]
      split
      · rename_i pair_hit
        step*
        simp only [Option.elim]
        refine ⟨by omega, by omega, le_rfl, bound, ?_⟩
        rw [tail, Tree.plan.eq_def]
        simp [paired, ev, pair_hit, i2_post, i3_post]
      · rename_i apart
        have np : ¬paired idx.val ((dview buf n.val).drop (i.val + 1)) := by
          simp [paired, tail, ev]
          exact fun eq => apart (UScalar.eq_of_val_eq (eq.trans i2_post.symm))
        rw [no_pair_plan np ss k bound]
        split
        · simp_all
        · step*
          simp only [Option.elim]
          exact ⟨by omega, by omega, by omega, by scalar_tac, by simp [*]⟩
    · rename_i last
      have np : ¬paired idx.val ((dview buf n.val).drop (i.val + 1)) := by
        have h : n.val ≤ next.val := le_of_not_gt last
        rw [List.drop_eq_nil_iff.mpr (by simp [dview]; omega)]
        simp [paired]
      rw [no_pair_plan np ss k bound]
      split
      · simp_all
      · step*
        simp only [Option.elim]
        exact ⟨by omega, by omega, by omega, by scalar_tac, by simp [*]⟩
  · have ev : idx.val % 2 ≠ 0 := by scalar_tac
    have np : ¬paired idx.val ((dview buf n.val).drop (i.val + 1)) := fun p => ev p.1
    rw [ite_eq_right even, no_pair_plan np ss k bound]
    split
    · simp_all
    · step*
      simp only [Option.elim]
      exact ⟨by omega, by omega, by omega, by scalar_tac, by simp [*]⟩

theorem level_with_oracle_eq {A : Type} (fmt : Commitment.Layout A)
    (hiv : fmt.iv = Commitment.LaneCodec.iv) (f : Channel.Table)
    (buf : Slice (Usize × Aeneas.Std.Array U8 32#usize)) (active : Usize)
    (siblings : Slice (Aeneas.Std.Array U8 32#usize)) (used : Usize)
    (size : active.val ≤ buf.val.length) (bound : used.val ≤ siblings.val.length)
    (prior : List Key) {l : Speculation.RawLog} (consistent : Sampling.Consistent f l) :
    let l₀ := Channel.log f l prior
    let r := Tree.plan (dview buf active.val) ((siblings.val.drop used.val).map toDigest)
    level (ParentOArrayU832.Blanket (Framing.keyOracle f)) buf active siblings used prior ⦃ out =>
      ∃ ys,
          Ironwood.Table.play f (Raw.program (Tree.each (Tree.parent fmt) r.1)) l₀ =
            (Channel.log f l out.2.2, ys) ∧
          match out.1 with
          | none => r.2 = none
          | some (next_active, next_used) =>
            next_active.val ≤ out.2.1.val.length ∧
            used.val ≤ next_used.val ∧ next_used.val ≤ siblings.val.length ∧
            ys = dview out.2.1 next_active.val ∧
            r.2 = some ((siblings.val.drop next_used.val).map toDigest) ⦄ := by
  intro l₀ r
  unfold level level_loop
  apply loop.spec_decr_nat
    (fun (p : Slice (Usize × Aeneas.Std.Array U8 32#usize) × Usize ×
      List Key × Usize × Usize) => active.val - p.2.2.2.1.val)
    (fun p =>
      let nd_cur := p.1
      let us_cur := p.2.1
      let l_cur := p.2.2.1
      let rd_cur := p.2.2.2.1
      let wr_cur := p.2.2.2.2
      active.val ≤ nd_cur.val.length ∧
      used.val ≤ us_cur.val ∧ us_cur.val ≤ siblings.val.length ∧
      wr_cur.val ≤ rd_cur.val ∧ rd_cur.val ≤ active.val ∧
      ∃ ps_done,
        r = (ps_done ++ (Tree.plan ((dview nd_cur active.val).drop rd_cur.val)
              ((siblings.val.drop us_cur.val).map toDigest)).1,
            (Tree.plan ((dview nd_cur active.val).drop rd_cur.val)
              ((siblings.val.drop us_cur.val).map toDigest)).2) ∧
        Ironwood.Table.play f (Raw.program (Tree.each (Tree.parent fmt) ps_done)) l₀ =
          (Channel.log f l l_cur, dview nd_cur wr_cur.val))
  · rintro ⟨nd_cur, us_cur, l_cur, rd_cur, wr_cur⟩
      ⟨hsz, hus_ge, hus_le, hwr_le, hrd_le, ps_done, hr_split, hplay_done⟩
    dsimp only at *
    unfold level_loop.body
    by_cases hlt : rd_cur < active
    · have hrd_lt : rd_cur.val < active.val := hlt
      rw [ite_eq_left hlt]
      step as ⟨idx_u, _, hp_node⟩
      apply WP.spec_bind (children_plan_eq nd_cur active rd_cur siblings us_cur hsz hrd_lt hus_le)
      intro ch_opt hch
      cases ch_opt with
      | none =>
        dsimp only at hch
        rw [hch, List.append_nil] at hr_split
        apply (WP.spec_ok _).mpr
        refine ⟨dview nd_cur wr_cur.val, ?_, ?_⟩
        · rw [hr_split]; exact hplay_done
        · rw [hr_split]
      | some quad =>
        rcases quad with ⟨left, right, next_rd, next_us⟩
        simp only [Option.elim] at hch
        obtain ⟨hrd_inc, hnrd_le, hnus_ge, hnus_le, hplan_step⟩ := hch
        have hidx_eq : idx_u.val = nd_cur.val[rd_cur.val].1.val := by simp [← hp_node]
        apply WP.spec_bind (hash_parent_with_eq fmt hiv f left right l_cur)
        rintro ⟨comb, l_next⟩ ⟨hpar, htrace⟩
        dsimp only [uncurry] at hpar htrace ⊢
        step as ⟨half_idx, hhalf⟩
        step
        have reset : index_mut_back p = nd_cur := by
          apply Slice.ext
          simp [index_mut_back_post, p_post]
        rw [reset]
        step as ⟨nd_next, hnd_next⟩
        step as ⟨wr_next, hwr_next⟩
        have hhalf_val : half_idx.val = nd_cur.val[rd_cur.val].1.val / 2 := by
          rw [hhalf, hidx_eq]
        let cur_pair : Pair Digest := (nd_cur.val[rd_cur.val].1.val / 2, toDigest left, toDigest right)
        have hpar_cur : Ironwood.Table.play f (Raw.program (Tree.parent fmt cur_pair)) (Channel.log f l l_cur) =
            (Channel.log f l l_next, (half_idx.val, toDigest comb)) := by
          rw [hhalf_val, htrace, hpar, Tree.parent, Front.chain_play, Tree.compression,
            Sampling.ask f _ _ _ (Channel.consistent f consistent l_cur)]
          simp only [Channel.log, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rfl
        refine ⟨by simpa [hnd_next] using hsz, le_trans hus_ge hnus_ge, hnus_le,
          by omega, hnrd_le, ⟨ps_done ++ [cur_pair], ?_, ?_⟩, by omega⟩
        · rw [hplan_step] at hr_split
          dsimp only [Tree.push] at hr_split
          rw [hnd_next, dview_unread _ _ _ _ _ (by omega), List.append_assoc, List.singleton_append]
          exact hr_split
        · rw [hwr_next, hnd_next, dview_written _ _ _ (by omega)]
          exact each_append_play f _ ps_done cur_pair l₀ _ _ _ _ hplay_done hpar_cur
    · rw [ite_eq_right hlt]
      have hrd_eq : rd_cur.val = active.val := by scalar_tac
      have hemp : (dview nd_cur active.val).drop rd_cur.val = [] :=
        List.drop_eq_nil_iff.mpr (by simp [dview]; omega)
      rw [hemp, show Tree.plan [] ((siblings.val.drop us_cur.val).map toDigest) =
        ([], some ((siblings.val.drop us_cur.val).map toDigest)) by rw [Tree.plan]] at hr_split
      rw [List.append_nil] at hr_split
      apply (WP.spec_ok _).mpr
      dsimp only
      refine ⟨dview nd_cur wr_cur.val, ?_, by omega, hus_ge, hus_le, rfl, ?_⟩
      · rw [hr_split]; exact hplay_done
      · rw [hr_split]
  · refine ⟨size, le_rfl, bound, le_rfl, Nat.zero_le _, [], ?_, ?_⟩
    · simp [r]
    · simp [l₀, Tree.each, dview, Table.play, Raw.program]


end Ironwood.Verifier.Rust.OuterMerkle
