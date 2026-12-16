import Rust.FieldChannel
import Rust.Observe
import Boundary.InnerGame

/-! One inner transcript instruction. Inputs stay in the same channel from
field absorption through verification. The continuation sees the actual
accepted vector and CV, and only the ordered first answers are recorded. -/
noncomputable section
namespace Ironwood.Verifier.Rust.InnerDraw
open Aeneas Aeneas.Std Result WP epoch_joinsplit.transcript epoch_joinsplit.field.gf128
open Ironwood.Boundary Ironwood.Boundary.Channel Ironwood.Boundary.FieldStream
open Ironwood.Boundary.Simulator Ironwood.Boundary.Simulator.Flow
open Ironwood.Verifier.Rust.FieldTrial
open Ironwood.Verifier.Rust.Positions (digest)
open Ironwood.Verifier.Rust.Framing (Stored nonceError compress)
open Ironwood.Security (Game Digest)
open scoped Classical
set_option maxRecDepth 5300
set_option maxHeartbeats 1400000

def width : Stage → U32
  | .init => 5#u32
  | .skip => 8#u32
  | .step _ => 6#u32
  | .mix | .frob _ => 4#u32

def fields : Stage → Usize
  | .init => 14#usize
  | .mix => 3#usize
  | _ => 1#usize

theorem bits (s : Stage) : (width s).val = s.bits := by cases s <;> rfl
theorem size (s : Stage) : (fields s).val = s.count := by cases s <;> rfl

theorem enough (s : Stage) : (fields s).val*2 ≤ front (decide (width s > 0#u32)) + s.more*8 := by
  have pos : width s > 0#u32 := by cases s <;> simp only [width] <;> decide
  rw [decide_eq_true pos,size]
  cases s <;> simp only [Stage.count,Stage.more] <;> decide

theorem total (s : Stage) :
    count (decide (width s > 0#u32)) (fields s).val = s.more + 1 := by
  have pos : width s > 0#u32 := by cases s <;> simp only [width] <;> decide
  rw [decide_eq_true pos,size]
  cases s <;> simp only [Stage.count,Stage.more] <;> decide

theorem coins (s : Stage) (f : Channel.Table) (b : Block) :
    List.ofFn (output (decide (width s > 0#u32)) (stream f b s.more) (fields s) (enough s)) =
      List.ofFn (s.coins f b).2 := by
  cases s <;> rfl

def limit : U64 := 18446744073709551615#u64

theorem nonce (s : Stage) {n : U64} {i : UInt16} (eq : n.val = i.toNat) :
    nonceError n limit (width s) = none ∧ n.bv = i.toBitVec.setWidth 64 := by
  have nz : width s ≠ 0#u32 := by cases s <;> simp only [width] <;> decide
  have hi : i.toNat < 2^16 := i.toBitVec.isLt
  have lt : ¬ n ≥ limit := by
    change ¬ n.val ≥ 2^64-1
    omega
  refine ⟨by simp [nonceError,nz,lt],?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth_of_le (by decide)]
  exact eq

variable {A : Type} (f : Channel.Table) (s : Stage) (accept : Accept A) (a : A)
    (allow : List F128 → Bool) (next : Digest → List F128 → Game Bool)

def send (c : ChainedChannel) (xs : Slice F128) (n : U64) : Result Response := do
  let (ch,cs) ← channel.ChainedChannel.absorb_fields (compress f) c xs []
  channel.ChainedChannel.verify_fields accept (compress f) (xof f)
    ch n (width s) limit (fields s) a cs []

def resume (r : Response) := match r.1 with
  | .Ok v => next (digest r.2.1.cv) v.val
  | .Err _ => .done false

def checked : Tagged.Next s := fun cv ys =>
  let v := List.ofFn ys
  if allow v then next cv v else .done false

def ready (r : Response) : Prop := match r.1 with
  | .Ok v => Stored (empty (digest r.2.1.cv)) r.2.1 ∧ v.val.length = s.count ∧ allow v.val
  | .Err _ => True

theorem game (filter_eq : ∀ v : Output, v.val.length = s.count →
      accept.call a (alloc.vec.Vec.deref v) = ok (allow v.val))
    {cv : Digest} {c : ChainedChannel} (h : Stored (empty cv) c)
    (xs : Slice F128) (room : (absorb f (empty cv) (Entry.fields xs.val)).pending.length ≤ 56)
    {n : U64} {i : UInt16} (eq : n.val = i.toNat)
    {l : Speculation.RawLog} (valid : Sampling.Consistent f l) :
    send f s accept a c xs n ⦃ r =>
      ready s allow r ∧ Sampling.Consistent f (log f l (keys r)) ∧
      Ironwood.Table.play f (Raw.program (resume next r)) (log f l (keys r)) =
        Ironwood.Table.play f (Raw.program
          (Tagged.game s cv (Entry.fields xs.val) i (checked s allow next))) l ⦄ := by
  unfold send
  have bound : s.more+1 < 2^64 := by cases s <;> norm_num [Stage.more]
  have le : (width s).val ≤ 64 := by rw [bits]; exact s.fits
  apply WP.spec_bind (Framing.fields_loop f h xs)
  rintro ⟨ch,cs⟩ ⟨stored,hcs⟩
  dsimp only at stored hcs
  subst cs
  apply WP.spec_mono (channel_eq f accept a allow (fields s) (by rw [size]; exact filter_eq)
    stored n limit (width s) le s.more bound (enough s))
  intro r result
  have same : prepare f (absorb f (empty cv) (Entry.fields xs.val)) s.bits =
        absorb f (empty cv) (Entry.fields xs.val) := by simp [prepare,not_lt.mpr room]
  simp only [FieldTrial.outcome,(nonce s eq).1,(nonce s eq).2,bits,same,total,coins] at result
  refine ⟨?_,Channel.consistent f valid _,?_⟩
  · split at result
    · split at result
      · rename_i pass
        obtain ⟨vs,ok,values,after,_⟩ := result
        rw [ready,ok]
        dsimp only
        rw [after.cv,values,List.length_ofFn]
        exact ⟨after,rfl,pass⟩
      · obtain ⟨err,_⟩ := result
        rw [ready,err]
        trivial
    · obtain ⟨err,_⟩ := result
      rw [ready,err]
      trivial
  · change _ = Ironwood.Table.play f _ (log f l (empty cv).calls)
    rw [Tagged.game,receive_eq _ _ _ _ valid,Tagged.draw_eq _ _ _ _ (Channel.consistent _ valid _)]
    unfold Tagged.good Tagged.block
    split
    · rename_i pass
      erw [ite_eq_left pass] at result
      split at result
      · rename_i pass'
        obtain ⟨vs,ok,values,after,used⟩ := result
        simp only [resume,ok,values,after.cv,used,checked,ite_eq_left pass',log,List.foldl_append]
        rfl
      · rename_i fail
        obtain ⟨err,_,used⟩ := result
        simp only [resume,err,used,checked,ite_eq_right fail,log,List.foldl_append]
        rfl
    · rename_i fail
      erw [ite_eq_right fail] at result
      obtain ⟨err,_,used⟩ := result
      rw [resume,err,used,log,List.foldl_append]
      rfl


theorem room (cv : Digest) (xs : List F128) (short : xs.length ≤ 3) :
    (absorb f (empty cv) (Entry.fields xs)).pending.length ≤ 56 := by
  rw [Channel.chunk _ _ _ (by simp [empty,fields_len]; omega)]
  simp [empty,fields_len]
  omega

theorem skip_room (cv : Digest) (msg : Skip) :
    (absorb f (empty cv) (Entry.fields (List.ofFn msg))).pending.length ≤ 56 := by
  rw [skip_absorb]
  simp [trailer,fields_len]


end Ironwood.Verifier.Rust.InnerDraw
