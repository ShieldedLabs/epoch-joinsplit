import Rust.FieldChannel
import Boundary.OuterGame

/-! Convert a raw field trial to the family used by the simulator. -/
noncomputable section
namespace Ironwood.Verifier.Rust.FieldTrial
open Aeneas Aeneas.Std Result WP epoch_joinsplit.transcript epoch_joinsplit.field.gf128
open Ironwood.Boundary Ironwood.Boundary.Channel Ironwood.Boundary.FieldStream
open Ironwood.Boundary.Simulator Ironwood.Boundary.Simulator.Flow
open Ironwood.Verifier.Rust.Positions (digest)
open Ironwood.Verifier.Rust.Framing (Stored nonceError compress)
open Ironwood.Security (Game Digest)
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600

variable {A B X : Type}

/-- The work tag and surplus limbs are outside the vector returned to Rust. -/
structure Format (s : Split B) (bits : U32) (k : Usize) (values : B → Fin k.val → F128) : Prop where
  le : bits.val ≤ 64
  small : s.more + 1 < 2^64
  fit : k.val*2 ≤ front (decide (bits > 0#u32)) + s.more*8
  size : count (decide (bits > 0#u32)) k.val = s.more + 1
  read : ∀ z : Batch s.more, output (decide (bits > 0#u32)) z k fit = values (s.iso z).1

private theorem usize_bound (k : Usize) : k.val < 2^64 := by
  have size : UScalarTy.Usize.numBits ≤ 64 := by
    change System.Platform.numBits ≤ 64
    rcases System.Platform.numBits_eq with h|h <;> omega
  exact lt_of_lt_of_le k.bv.isLt (Nat.pow_le_pow_right (by decide) size)

theorem Format.plain (k : Usize) :
    Format (Split.plain k.val) 0#u32 k id := by
  have lim := usize_bound k
  refine ⟨by decide,?_,(Split.minimal_plain k.val _).mp le_rfl,?_,fun z => rfl⟩
  · change Split.plainMore k.val + 1 < 2^64
    unfold Split.plainMore
    omega
  · change 1+(k.val*2+7-4)/8 = Split.plainMore k.val+1
    unfold Split.plainMore
    omega

theorem Format.work (bits : U32) (pos : bits > 0#u32) (le : bits.val ≤ 64) (k : Usize) :
    Format (Split.tagged bits.val k.val le) bits k Prod.snd := by
  have lim := usize_bound k
  have fit : k.val*2 ≤ front (decide (bits > 0#u32)) + Split.workMore k.val*8 := by
    rw [decide_eq_true pos]
    exact (Split.minimal_work k.val _).mp le_rfl
  refine ⟨le,?_,fit,?_,?_⟩
  · change Split.workMore k.val + 1 < 2^64
    unfold Split.workMore
    omega
  · rw [decide_eq_true pos]
    change 1+(k.val*2+7-3)/8 = Split.workMore k.val+1
    unfold Split.workMore
    omega
  · intro z
    suffices ∀ (w : Bool) (h : w = true) (hf : k.val*2 ≤ front w + Split.workMore k.val*8),
        output w z k hf = ((Split.tagged bits.val k.val le).iso z).1.2 from
      this _ (decide_eq_true pos) fit
    rintro _ rfl _
    rfl

theorem Format.map {s : Split B} {bits : U32} {k : Usize} {v : B → Fin k.val → F128}
    (code : Format s bits k v) (e : B ≃ A) :
    Format (s.map e) bits k (v ∘ e.symm) := by
  refine ⟨code.le,code.small,code.fit,code.size,?_⟩
  intro z
  change _ = v (e.symm (e (s.iso z).1))
  rw [Equiv.symm_apply_apply]
  exact code.read z

variable (f : Channel.Table) {bits : U32} {k : Usize} {s : Split B} {values : B → Fin k.val → F128}
    (allow : List F128 → Bool) (next : Digest → List F128 → Game (Option X))

def proceed (values : B → Fin k.val → F128) (cv : Digest) (y : B) :=
  let vs := List.ofFn (values y)
  if allow vs then next cv vs else .done none

def continueWith (r : Response) := match r.1 with
  | .Ok v => next (digest r.2.1.cv) v.val
  | .Err _ => .done none

def attempt (s : Split B) (values : B → Fin k.val → F128)
    (t : State) (n limit : U64) (bits : U32) : Game (Option X) :=
  match nonceError n limit bits with
  | some _ => .done none
  | none => Squeeze.prepare s bits.val (proceed allow next values) t n.bv

theorem replay_draw {t : State} (code : Format s bits k values) (n limit : U64) {r : Response}
    (result : outcome f allow t n limit bits k s.more code.fit r)
    {l : Speculation.RawLog} (valid : Sampling.Consistent f l) :
    Ironwood.Table.play f (Raw.program (continueWith next r)) (log f l (keys r)) =
      Ironwood.Table.play f (Raw.program (attempt allow next s values t n limit bits))
        (log f l t.calls) := by
  unfold outcome at result
  unfold attempt
  cases en : nonceError n limit bits with
  | some e =>
    rw [en] at result
    obtain ⟨err,_,used⟩ := result
    simp only [continueWith,err,used,List.append_nil]
  | none =>
    rw [en] at result
    dsimp only at result ⊢
    rw [Squeeze.prepare_eq _ _ _ _ _ _ valid,Squeeze.draw_eq _ _ _ _ _ (Channel.consistent _ valid _)]
    let p := prepare f t bits.val
    let b := block p bits.val n.bv
    have tag : (Query.eight (stream f b s.more 0) 7).val < 2^(64-bits.val) ↔
        Squeeze.valid bits.val (f (key b 0)) := Iff.rfl
    split
    · rename_i pass
      rw [ite_eq_left (tag.mpr pass),code.size,code.read] at result
      have seen : log f l (p.calls ++ queries b (s.more+1)) =
          recorded f (log f l p.calls) b s.more := by
        rw [log,List.foldl_append]
        rfl
      split at result
      · rename_i good
        obtain ⟨v,ok,eq,stored,used⟩ := result
        simp only [continueWith,ok,used,stored.cv,eq]
        rw [seen,proceed,Split.read,ite_eq_left good]
        rfl
      · rename_i bad
        obtain ⟨err,_,used⟩ := result
        rw [continueWith,err,used,seen,proceed,Split.read,ite_eq_right bad]
    · rename_i miss
      rw [ite_eq_right (mt tag.mp miss)] at result
      obtain ⟨err,_,used⟩ := result
      rw [continueWith,err,used,log,List.foldl_append]
      rfl

theorem simulate (accept : Accept A) (a : A) (code : Format s bits k values)
    (filter_eq : ∀ v : Output, v.val.length = k.val →
      accept.call a (alloc.vec.Vec.deref v) = ok (allow v.val))
    {t : State} {c : ChainedChannel} (h : Stored t c) (n limit : U64)
    {l : Speculation.RawLog} (valid : Sampling.Consistent f l) :
    channel.ChainedChannel.verify_fields accept (compress f) (xof f) c n bits limit k a t.calls []
      ⦃ r => Ironwood.Table.play f (Raw.program (continueWith next r)) (log f l (keys r)) =
        Ironwood.Table.play f (Raw.program (attempt allow next s values t n limit bits))
          (log f l t.calls) ⦄ := by
  apply WP.spec_mono (channel_eq f accept a allow k filter_eq h n limit bits code.le
    s.more code.small code.fit)
  exact fun _ result => replay_draw f allow next code n limit result valid


end Ironwood.Verifier.Rust.FieldTrial
