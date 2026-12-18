import Rust.MerkleBatch
import Boundary.Compression.OuterAuthenticate

/-! The production authenticator consumes exactly the digest window used by
the stage game, returns those digests to the transcript and checks the root. -/
noncomputable section
namespace Ironwood.Verifier.Rust.OuterMerkle
variable {origin : ByteArray}
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 epoch_joinsplit.outer.opening
open Drift Binary
open Ironwood.Security (Key Digest)
open Ironwood.Boundary Simulator Simulator.Flow
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

private theorem window_eq {r w} (aligned : Wire.Aligned origin r w) :
    codec.WireReader.digest_window r ⦃ s =>
      s.val.length = (w.bytes.size-w.offset)/32 ∧
      ∀ n, (s.val.take n).map toDigest = w.window n ⦄ := by
  apply WP.spec_mono (Wire.window aligned)
  rintro s ⟨len,view⟩
  refine ⟨len,fun n => ?_⟩
  have h := congrArg (List.map Channel.seed) (view n)
  change (s.val.take n).map (fun x => Channel.seed (EntryCodec.bytes x.val)) = _
  simp only [List.map_map, Function.comp_def, seed_rootBytes] at h
  exact h.trans (List.map_id _)

theorem authenticate_eq (f : Channel.Table) {s : Outer.Schedule}
    (stage_id : U16) {n_blocks : ℕ} (width : 2 ^ s.shape.depth = n_blocks * 4)
    (hn_pos : 1 ≤ n_blocks) (hn_le : n_blocks ≤ 16)
    (hfits : 2 ^ s.shape.depth ≤ 32) (hlog_le : s.logN ≤ 48)
    (path : Path F128 s.shape.depth 0)
    (pos : Fin s.queries ↪ s.Position) (pos_u : Fin s.queries → Usize)
    (hpos_eq : ∀ j, (pos_u j).val = (pos j).val)
    (y : Fin s.queries → F128) (f_fronts : Opening.Fronts s)
    (folds : Slice F128) (positions : Slice Usize) (values sent : Slice F128)
    (hcoins : folds.val = Verifier.Leaf.draws path)
    (hids : positions.val = List.ofFn pos_u)
    (hys : values.val = List.ofFn y)
    (hsent : sent.val = List.ofFn f_fronts)
    (cap : sent.val.length < Usize.max) (levels : Usize) (height : levels.val = s.logN)
    (root : Wire.Digest) {r w} (aligned : Wire.Aligned origin r w)
    (prior : List Key) {l : Speculation.RawLog} (consistent : Sampling.Consistent f l) :
    let fmt := Commitment.LaneCodec.layout stage_id.bv s.shape.depth n_blocks width
    let ss := w.window (Opening.siblings pos)
    authenticate (Framing.keyOracle f) r prior stage_id levels folds positions values sent root ⦃ z =>
      ∀ result, z.1 = some result →
        result.val.map toDigest = ss ∧ ss.length = Opening.siblings pos ∧
        Wire.Aligned origin z.2.1 (w.advance ss) ∧
        Drift.Table.play f (Raw.program (Tree.batch fmt path pos y (Opening.sent f_fronts) ss))
          (Channel.log f l prior) = (Channel.log f l z.2.2,some (toDigest root)) ⦄ := by
  intro fmt ss
  unfold authenticate
  apply WP.spec_bind (inverse folds)
  rintro o ho
  rw [ho,hcoins,Verifier.Leaf.weight_eq]
  split
  · simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  rename_i nz
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,bind_ok,F128.ZERO]
  have depth : folds.len.val = s.shape.depth := by
    simpa [Slice.len,hcoins] using Verifier.Leaf.length_draws path
  have small : s.shape.depth < 32 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have bits : folds.len.val < UScalarTy.Usize.numBits := by
    rw [depth]
    change s.shape.depth < System.Platform.numBits
    rcases System.Platform.numBits_eq with hb | hb <;> omega
  have bound : 2^s.shape.depth < Usize.size := by
    rw [Usize.size_scalarTac_eq.2]
    apply Nat.pow_lt_pow_right (by decide)
    rcases System.Platform.numBits_eq with hb | hb <;> omega
  step as ⟨widthU,shift⟩
  have hw : widthU.val = 2 ^ s.shape.depth := by
    rw [shift,Nat.shiftLeft_eq,depth,one_mul,Nat.mod_eq_of_lt bound]
  step as ⟨leaf,back,buf⟩
  have space : leaf.val.length = 2 ^ s.shape.depth := by simp [buf,hw,hfits]
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  apply WP.spec_bind (batch_with_oracle_eq f stage_id width hn_pos hn_le hfits hlog_le
    path pos pos_u hpos_eq y f_fronts folds positions values sent leaf hcoins hids hys hsent
    space cap widthU hw prior consistent)
  rintro ⟨calls,nodes⟩ ⟨indices,batch⟩
  apply WP.spec_bind (window_eq aligned)
  rintro window ⟨len,read⟩
  simp only [lift,bind_ok,alloc.vec.Vec.deref_mut]
  apply WP.spec_bind (prefix_with_oracle_eq fmt f rfl nodes.slice levels window calls consistent)
  rintro ⟨opt,_,more⟩ checked
  dsimp only at checked
  cases opt with
  | none =>
    simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  | some pair =>
    rcases pair with ⟨digest,used⟩
    obtain ⟨eq,fit,play⟩ := checked digest used rfl
    rw [height,indices] at eq fit play
    change used.val = Opening.siblings pos at eq
    rw [read] at play
    simp
    apply WP.spec_bind (digest_eq_spec digest root)
    rintro b hb
    split
    · rename_i success
      have matched : toDigest digest = toDigest root := of_decide_eq_true (hb.symm.trans success)
      rw [len] at fit
      change Opening.siblings pos ≤ (w.bytes.size - w.offset) / 32 at fit
      have size : ss.length = Opening.siblings pos := by
        simp only [ss,WireIn.window,List.length_ofFn,min_eq_left fit]
      apply WP.spec_bind (Wire.advance aligned used ss (size.trans eq.symm) (eq.trans_le fit))
      rintro ⟨ok',next⟩ ⟨pass,moved⟩
      dsimp only at pass moved
      simp [pass]
      step as ⟨sub,subval,sublen⟩
      intro result same
      cases same
      refine ⟨?_,size,moved,?_⟩
      · simp [subval,List.slice,eq,read,ss]
      · rw [Tree.batch,ite_eq_right nz,Front.chain_play,batch]
        rw [← matched]
        exact play
    · exact (WP.spec_ok _).mpr (fun _ h => nomatch h)

end Ironwood.Verifier.Rust.OuterMerkle
