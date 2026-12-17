import Rust.MerkleLeaf
import Rust.MerklePrefix
import Rust.Reconstruct
import Boundary.Compression.OuterAuth

/-! Iterate over the queried positions in wire order. The leaf buffer is
reused, while the vector grows by exactly one position and digest. -/
noncomputable section
namespace Ironwood.Verifier.Rust.OuterMerkle
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit epoch_joinsplit.field.gf128 epoch_joinsplit.outer.opening
open DriftLab Binary
open Ironwood.Security (Key Digest)
open Ironwood.Boundary Simulator Simulator.Flow
open Ironwood.Verifier.Frontier (Node)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

private def chunk (b : Nat) (sent : List F128) (i : Nat) :=
  let stride := 2^b - 1
  (sent.drop (i * stride)).take stride

theorem chunk_ofFn_eq_lanes {s : Outer.Schedule} (f_fronts : Opening.Fronts s) (j : Fin s.queries) :
    chunk s.shape.depth (List.ofFn f_fronts) j.val = Opening.lanes f_fronts j := by
  unfold chunk Opening.lanes
  change ((List.ofFn f_fronts).drop (j.val * Opening.stride s)).take (Opening.stride s) = _
  have hlen : ((List.ofFn f_fronts).drop (j.val * Opening.stride s)).length =
      (s.queries - j.val) * Opening.stride s := by
    rw [List.length_drop, List.length_ofFn, ← Nat.sub_mul]
  apply List.ext_getElem
  · rw [List.length_take, hlen, List.length_ofFn]
    have : Opening.stride s ≤ (s.queries - j.val) * Opening.stride s :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  intro m hm1 hm2
  rw [List.length_ofFn] at hm2
  rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
  congr 1
  ext
  simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

theorem batch_with_oracle_eq (f : Channel.Table) {s : Outer.Schedule}
    (stage_id : U16) {n_blocks : ℕ} (width : 2 ^ s.shape.depth = n_blocks * 4)
    (hn_pos : 1 ≤ n_blocks) (hn_le : n_blocks ≤ 16)
    (hfits : 2 ^ s.shape.depth ≤ 32) (hlog_le : s.logN ≤ 48)
    (path : Path F128 s.shape.depth 0)
    (pos : Fin s.queries ↪ s.Position) (pos_u : Fin s.queries → Usize)
    (hpos_eq : ∀ j, (pos_u j).val = (pos j).val)
    (y : Fin s.queries → F128) (f_fronts : Opening.Fronts s)
    (folds : Slice F128) (positions : Slice Usize) (values sent scratch : Slice F128)
    (hcoins : folds.val = Verifier.Leaf.draws path)
    (hids : positions.val = List.ofFn pos_u)
    (hys : values.val = List.ofFn y)
    (hsent : sent.val = List.ofFn f_fronts)
    (hspace : scratch.val.length = 2 ^ s.shape.depth)
    (cap : sent.val.length < Usize.max) (w : Usize) (hw : w.val = 2 ^ s.shape.depth)
    (prior : List Key) {l : Speculation.RawLog} (consistent : Sampling.Consistent f l) :
    let fmt := Commitment.LaneCodec.layout stage_id.bv s.shape.depth n_blocks width
    authenticate_loop (Framing.keyOracle f) ⟨⟨positions,0⟩,0#usize⟩ prior stage_id folds values
      sent (Commitment.Projection.coefficient path)⁻¹ w scratch
        (alloc.vec.Vec.with_capacity _ positions.len) ⦃ q =>
      let ds := dview q.2.slice q.2.slice.val.length
      ds.map Prod.fst = (List.finRange s.queries).map (fun i => (pos i).val) ∧
      Table.play f (Raw.program (Tree.each (Flow.Tree.node fmt path pos y (Opening.sent f_fronts))
        (List.finRange s.queries))) (Channel.log f l prior) = (Channel.log f l q.1,ds) ⦄ := by
  intro fmt
  have hnv : values.val.length = s.queries := by simp [hys]
  have hnp : positions.val.length = s.queries := by simp [hids]
  have hwire : sent.val.length = s.queries * (w.val-1) := by
    rw [hsent,List.length_ofFn,hw]; rfl
  have htwo_pos : 0 < 2 ^ s.shape.depth := Nat.two_pow_pos _
  unfold authenticate_loop
  apply loop.spec_decr_nat
    (fun (p : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Usize) × List Key ×
      Slice F128 × alloc.vec.Vec (Usize × Wire.Digest)) => s.queries - p.1.count.val)
    (fun p =>
      let i := p.1.count.val
      let js := (List.finRange s.queries).take i
      let ds := p.2.2.2.val.map fun a => (a.1.val,toDigest a.2)
      p.1.iter = ⟨positions,i⟩ ∧ p.2.2.1.val.length = 2 ^ s.shape.depth ∧
      p.2.2.2.val.length = i ∧ i ≤ s.queries ∧
      ds.map Prod.fst = js.map (fun j => (pos j).val) ∧
      Table.play f (Raw.program (Tree.each (Flow.Tree.node fmt path pos y (Opening.sent f_fronts)) js))
        (Channel.log f l prior) = (Channel.log f l p.2.1,ds))
  · rintro ⟨⟨it,idx⟩,calls,sc_cur,nd_cur⟩ ⟨hit,hsc_len,hnd_len,hle,ids,played⟩
    dsimp only at *
    subst it
    simp only [authenticate_loop.body,core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next]
    split
    · rename_i lt
      have hi : idx.val < s.queries := by scalar_tac
      let j : Fin s.queries := ⟨idx.val, hi⟩
      have hupper := Nat.mul_le_mul_right (w.val-1) hi
      rw [Nat.succ_mul, ← hwire] at hupper
      simp only [bind_ok]
      step as ⟨idx_next,hidx_next⟩
      step as ⟨stride,hstep⟩
      step as ⟨start,hstart⟩
      step as ⟨fv,hfv⟩
      step as ⟨stop,hstop⟩
      step as ⟨i2,hi2⟩
      step as ⟨sub,hsub_val,hsub_len⟩
      have hstep_sz : stride.val = 2 ^ s.shape.depth - 1 := by omega
      have end_eq : i2.val = start.val + stride.val := by omega
      have hblock : sub.val = Opening.lanes f_fronts j := by
        rw [← chunk_ofFn_eq_lanes f_fronts j, ← hsent]
        simp [hsub_val, List.slice, end_eq, hstart, hstep_sz, chunk, j]
      have hlen_sub : sub.val.length + 1 = 2 ^ s.shape.depth := by
        rw [← Slice.length, hsub_len]; omega
      have hshape : sc_cur.val.length = 2 ^ folds.val.length := by
        rw [hcoins, show (Verifier.Leaf.draws path).length = s.shape.depth by
          simpa using Verifier.Leaf.length_draws path, hsc_len]
      apply WP.spec_bind (reconstruct_leaf_eq folds sub sc_cur
        (Commitment.Projection.coefficient path)⁻¹ fv (by omega) (by omega) hshape)
      intro scratch1 scratch1_post
      have hp_eq : positions.val[idx.val]'(by omega) = pos_u j := by simp [hids,j]
      have hfv_eq : fv = y j := by simp [hfv, hys, j]
      have hfull : scratch1.val = Verifier.Leaf.lanes
          (Commitment.Projection.restore path (y j) (Opening.sent f_fronts j)) := by
        rw [scratch1_post, hcoins, hfv_eq, Verifier.Leaf.reconstruct_eq path _ _ hlen_sub, hblock]
        rfl
      simp only [lift, bind_ok]
      let pos64 : U64 := UScalar.cast .U64 (positions.val[idx.val]'(by omega))
      have hpos64_val : pos64.val = (pos j).val := by
        change (UScalar.cast .U64 (positions.val[idx.val]'(by omega))).val = (pos j).val
        rw [UScalar.cast_val_eq, hp_eq, hpos_eq j]
        show (pos j).val % 2 ^ 64 = (pos j).val
        apply Nat.mod_eq_of_lt
        exact lt_of_lt_of_le (pos j).isLt (Nat.pow_le_pow_right (by decide) (by omega : s.logN ≤ 64))
      have hpos48 : pos64.val < 2 ^ 48 := by
        rw [hpos64_val]
        exact lt_of_lt_of_le (pos j).isLt (Nat.pow_le_pow_right (by decide) hlog_le)
      apply WP.spec_bind (hash_leaf_with_eq f stage_id pos64 scratch1 width hn_pos hn_le
        hpos48 _ hfull calls consistent)
      rintro ⟨dig,more⟩ leaf
      dsimp only [uncurry] at leaf ⊢
      step as ⟨nodes,pushed⟩
      change nodes.val = nd_cur.val ++ [(positions.val[idx.val]'(by omega),dig)] at pushed
      rw [hp_eq] at pushed
      have node : Table.play f (Raw.program (Flow.Tree.node fmt path pos y (Opening.sent f_fronts) j))
          (Channel.log f l calls) = (Channel.log f l more, ((pos j).val,toDigest dig)) := by
        unfold Flow.Tree.node Flow.Tree.leaf
        rw [Front.chain_play, ← hpos64_val, ← leaf]
        rfl
      have take : (List.finRange s.queries).take idx_next.val =
          (List.finRange s.queries).take idx.val ++ [j] := by
        rw [hidx_next,List.take_succ_eq_append_getElem (by simp [hi])]
        simp [j]
      refine ⟨by rw [hidx_next],by rw [hfull,Verifier.Leaf.length_lanes],
        by simp [pushed,hnd_len,hidx_next],by omega,?_,?_,by omega⟩
      · rw [pushed,List.map_append,List.map_append,ids,take,List.map_append]
        simp only [List.map_cons,List.map_nil,hpos_eq]
      · rw [pushed,List.map_append,take]
        simp only [List.map_cons,List.map_nil,hpos_eq]
        exact each_append_play f _ _ j _ _ _ _ _ played node
    · have eq : idx.val = s.queries := by scalar_tac
      rw [bind_ok]
      erw [bind_ok]
      refine (WP.spec_ok _).mpr ?_
      simp only [eq,List.take_of_length_le (by simp : (List.finRange s.queries).length ≤ s.queries)]
        at ids played
      simp only [dview,List.take_length]
      exact ⟨ids,played⟩
  · exact ⟨rfl,hspace,rfl,Nat.zero_le _,rfl,rfl⟩

end Ironwood.Verifier.Rust.OuterMerkle
