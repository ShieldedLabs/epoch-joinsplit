import Rust.First

/-! Stage entry and every fold sample a flat vector, then split it
into consecutive points. The remaining fold coordinates precede the
coefficient coordinates in each point. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Wire
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.transcript epoch_joinsplit.field.gf128
open Ironwood.Boundary FieldStream Simulator Simulator.Flow
open First (methods Tracks)
open EntryCodec (Live)
open Draw (bind_eq_ok post)
open Anchors (Values)
open Ironwood.Security (Digest Game)
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable (f : Channel.Table) {s : Channel.State} {c : Live} (tracked : Tracks s c)
    {after : Live}

include tracked in
private theorem vector (k : Usize) {v : Values}
    (run : (methods f).verify_and_sample_vec c 0#u64 0#u32 k = ok (.Ok v,after)) :
    let b := First.request s
    v.val = List.ofFn ((Split.plain k.val).read f b) ∧
    Framing.Stored (Channel.empty (f (key b 0)).1 after.oracle) after.channel ∧
    ∀ {X : Type} (next : Digest → (Fin k.val → F128) → Game (Option X)) l,
      Sampling.Consistent f l →
      Drift.Table.play f (Raw.program (Squeeze.prepare (Split.plain k.val) 0 next s 0))
        (Channel.log f l s.calls) =
      Drift.Table.play f (Raw.program (next (f (key b 0)).1 ((Split.plain k.val).read f b)))
        (Channel.log f l after.oracle) := by
  intro b
  simp [unfiltered,
    OracleChannel.Insts.Epoch_joinsplitTranscriptVerifierChannel.verify_and_sample_filtered_vec,
    tracked.2] at run
  obtain ⟨⟨res,ch,t⟩,trial,run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  have small : (Split.plain k.val).more+1 < 2^64 := by
    have lt : k.val < 2^64 := by
      have bound := k.bv.isLt
      change k.val < 2^System.Platform.numBits at bound
      rcases System.Platform.numBits_eq with h|h <;> rw [h] at bound <;> omega
    change (2*k.val+3)/8+1 < 2^64
    omega
  have size : FieldTrial.count false k.val = (Split.plain k.val).more+1 := by
    change 1 + (k.val*2+7-4)/8 = (2*k.val+3)/8+1
    omega
  obtain ⟨_,_,fields,stored,play⟩ := Replay.fields f tracked.1 0#u64 _ 0#u32
    (by decide) _ k () (Split.plain k.val) small ((Split.minimal_plain _ _).mp le_rfl) size trial
  exact ⟨fields,stored,play⟩

def coordinates {m n : ℕ} (p : (Fin n → F128) × (Fin m → F128)) :=
  List.ofFn p.1 ++ List.ofFn p.2

private theorem group {m n count : ℕ} (b : Block) (i : Fin count) :
    ((List.ofFn ((Split.plain (count*(n+m))).read f b)).drop (i.val*(n+m))).take (n+m) =
      coordinates ((Split.points m n count).read f b i) := by
  rw [Split.point_order]
  let a := (Split.plain (count*(n+m))).read f b
  have enough := Nat.mul_le_mul_right (n+m) i.isLt
  rw [Nat.succ_mul] at enough
  let v := fun j : Fin (n+m) => a ⟨i.val*(n+m)+j.val,by omega⟩
  have eq : coordinates (Entry.split n m v) = List.ofFn v := by
    rw [List.ofFn_add]; rfl
  rw [eq]
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,List.length_ofFn]; omega
  · intro j h k
    rw [List.getElem_take,List.getElem_drop,List.getElem_ofFn,List.getElem_ofFn]

include tracked in
theorem sample (count dim : Usize) (m n : ℕ) (width : dim.val = n+m)
    {ps : alloc.vec.Vec Values}
    (run : outer.exchange.sample_points (methods f) c count dim = ok (.Ok ps,after)) :
    ∃ d p, ps.val.map alloc.vec.Vec.val = List.ofFn (fun i => coordinates (p i)) ∧
      Framing.Stored (Channel.empty d after.oracle) after.channel ∧
      ∀ {X : Type} (next : Digest → (Fin count.val → Drift.Binary.Point F128 m n) →
          Game (Option X)) l, Sampling.Consistent f l →
        Drift.Table.play f (Raw.program (Squeeze.prepare (Split.points m n count.val) 0 next s 0))
          (Channel.log f l s.calls) =
        Drift.Table.play f (Raw.program (next d p)) (Channel.log f l after.oracle) := by
  unfold outer.exchange.sample_points at run
  obtain ⟨k,mul,run⟩ := bind_eq_ok run
  have size : k.val = count.val * dim.val := by
    have h := UScalar.mul_equiv count dim
    change UScalar.mul count dim = ok k at mul
    rw [mul] at h
    exact h.2.1
  obtain ⟨⟨res,ch⟩,trial,run⟩ := bind_eq_ok run
  cases res with
  | Err e =>
    obtain ⟨_,_,run⟩ := bind_eq_ok run
    cases Result.ok_injective run
  | Ok v =>
    obtain ⟨out,pack,run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    have h := vector f tracked k trial
    rw [size,width] at h
    obtain ⟨items,kept,play⟩ := h
    have len : v.val.length = count.val * dim.val := by rw [items,List.length_ofFn,width]
    obtain ⟨length,order⟩ := post pack (Anchors.sample_points_loop_eq _ _ _ len)
    let b := First.request s
    refine ⟨_,(Split.points m n count.val).read f b,?_,kept,?_⟩
    · apply List.ext_getElem
      · rw [List.length_map,List.length_ofFn]; exact length
      intro i hi hj
      rw [List.getElem_map,List.getElem_ofFn,order,items,width]
      exact group f b ⟨i,by simpa using hj⟩
    · intro X next l ok
      exact play (fun d y => next d fun i => Entry.split n m fun j =>
        y (finProdFinEquiv (i,j))) l ok

end Ironwood.Verifier.Rust.Wire
