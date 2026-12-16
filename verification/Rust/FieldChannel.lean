import Rust.CheckedBlock
import Rust.FieldGame

/-! The field trial callback receives actual compression inputs. Record
the complete keys, including metadata, in the order sent by Rust. -/
noncomputable section
namespace Ironwood.Verifier.Rust.FieldTrial
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.transcript epoch_joinsplit.transcript.cursor epoch_joinsplit.field.gf128
open Ironwood.Boundary Ironwood.Boundary.FieldStream Ironwood.Boundary.Channel
open Ironwood.Verifier.Rust.Positions
open Ironwood.Verifier.Rust.Framing (Stored nonceError readBlock rawKey compress reset)
open Ironwood.Security (Key Digest)
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

variable (f : Channel.Table)

def xof : Xof (List Key) :=
  let reply := fun a => encode (f (rawKey a))
  ⟨⟨fun _ a => ok (reply a)⟩,fun calls a => ok (reply a,calls ++ [rawKey a])⟩

def family (input : Input) : Block := (digest input.cv,readBlock input.block)

def queries (b : Block) (n : ℕ) := squeezeKeys b (List.range n)

theorem batch (input : Input) (m : ℕ) :
    HasBatch ⟨xof f,input⟩ (queries (family input)) (stream f (family input) m) := by
  intro i hi
  simp only [Input.squeeze,Framing.flags,xof,bind_ok]
  apply (WP.spec_ok _).mpr
  have same : BitVec.ofNat 64 i.val = i.bv := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i.val < 2^64 from i.bv.isLt)]
    rfl
  constructor
  · simp only [stream,key,same]
    exact encoded _
  · simp only [queries,squeezeKeys,List.range_succ,List.map_append,List.map_singleton,same]
    rfl

abbrev Output := alloc.vec.Vec F128
def view (v : Option (CV × Output)) := v.map fun p => (digest p.1,p.2.val)

theorem trial (input : Input) (bits : U32) (le : bits.val ≤ 64) (k : Usize)
    (m : ℕ) (small : m+1 < 2^64)
    (fit : k.val*2 ≤ front (decide (bits > 0#u32)) + m*8) :
    let b := family input
    let z := stream f b m
    let w := decide (bits > 0#u32)
    Cursor.field_trial (xof f) make bits k input [] () ⦃ o =>
      if (Query.eight (z 0) 7).val < 2^(64-bits.val) then
        view o.1 = some ((z 0).1,List.ofFn (output w z k fit)) ∧
          o.2 = queries b (count w k.val)
      else o = (none,queries b 1) ⦄ := by
  intro b z w
  have h := collect_eq _ _ bits le k _ (batch f input m) small fit
  unfold collect at h
  change (do
    let (v,cs) ← Cursor.field_trial (xof f) make bits k input [] ()
    ok (v.map (fun p => (p.1,p.2.val)),cs)) ⦃ _ ⦄ at h
  cases eq : Cursor.field_trial (xof f) make bits k input [] () with
  | vis e k => simp [eq] at h
  | div => simp [eq] at h
  | ret p =>
    rcases p with ⟨_|⟨cv,v⟩,cs⟩ <;>
      simp [eq,observed,view,b,z,w] at h ⊢ <;> tauto

abbrev Accept (A : Type) := core.ops.function.Fn A (Slice F128) Bool

variable {A : Type} (accept : Accept A)

theorem constructor_eq :
    channel.ChainedChannel.verify_fields.closure.Insts.CoreOpsFunctionFnPairU64U64F128
      accept (compress f) (xof f) = make := by
  rfl


abbrev Response := core.result.Result Output ChannelError × ChainedChannel × List Key × List Key

def keys (r : Response) := r.2.2.1 ++ r.2.2.2

def rejected (s : State) (cs : List Key) (e : ChannelError) (r : Response) :=
  r.1 = .Err e ∧ Stored s r.2.1 ∧ keys r = s.calls ++ cs

def accepted (d : Digest) (xs : List F128) (cs : List Key) (r : Response) :=
  ∃ v, r.1 = .Ok v ∧ v.val = xs ∧ Stored (empty d) r.2.1 ∧ keys r = cs

variable (a : A) (allow : List F128 → Bool)

def outcome (s : State) (n limit : U64) (bits : U32) (k : Usize) (m : ℕ)
    (fit : k.val*2 ≤ front (decide (bits > 0#u32)) + m*8) (r : Response) :=
  match nonceError n limit bits with
  | some e => rejected s [] e r
  | none =>
    let t := prepare f s bits.val
    let b := block t bits.val n.bv
    let z := stream f b m
    let w := decide (bits > 0#u32)
    if (Query.eight (z 0) 7).val < 2^(64-bits.val) then
      let vs := List.ofFn (output w z k fit)
      let cs := queries b (count w k.val)
      if allow vs then accepted (z 0).1 vs (t.calls ++ cs) r
      else rejected t cs .ChallengeRejected r
    else rejected t (queries b 1) .InvalidPowNonce r

theorem channel_eq (k : Usize) (filter_eq : ∀ v : Output, v.val.length = k.val →
      accept.call a (alloc.vec.Vec.deref v) = ok (allow v.val))
    {s : State} {c : ChainedChannel} (h : Stored s c)
    (n limit : U64) (bits : U32) (le : bits.val ≤ 64)
    (m : ℕ) (small : m+1 < 2^64)
    (fit : k.val*2 ≤ front (decide (bits > 0#u32)) + m*8) :
    channel.ChainedChannel.verify_fields accept (compress f) (xof f) c n bits limit k a s.calls []
      ⦃ r => outcome f allow s n limit bits k m fit r ⦄ := by
  unfold channel.ChainedChannel.verify_fields
  rw [constructor_eq]
  apply WP.spec_bind (Framing.checked f h n limit bits)
  rintro ⟨err,cur,prev⟩ checked
  cases err with
  | Err e =>
    obtain ⟨fail,back⟩ := checked
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj back
    apply (WP.spec_ok _).mpr
    rw [outcome,fail]
    exact ⟨rfl,h,rfl⟩
  | Ok pair =>
    obtain ⟨cv,buf⟩ := pair
    obtain ⟨valid,⟨stored,log⟩,same⟩ := checked
    dsimp only at stored log same
    let t := prepare f s bits.val
    let b := block t bits.val n.bv
    have eq : family ⟨cv,buf⟩ = b := same
    apply WP.spec_bind (trial f ⟨cv,buf⟩ bits le k m small fit)
    rintro ⟨o,cs⟩ result
    dsimp only at result
    rw [eq] at result
    dsimp only [b,t] at result
    split at result
    · rename_i tag
      obtain ⟨value,calls⟩ := result
      cases o with
      | none => cases value
      | some p =>
        obtain ⟨next,v⟩ := p
        simp only [view,Option.map_some,Option.some.injEq,Prod.mk.injEq] at value
        have len : v.val.length = k.val := by rw [value.2,List.length_ofFn]
        have allows : accept.call a (alloc.vec.Vec.deref v) ⦃ x => x = allow v.val ⦄ := by
          rw [filter_eq v len]
          exact (WP.spec_ok _).mpr rfl
        apply WP.spec_bind allows
        rintro _ rfl
        split
        · rename_i pass
          apply WP.spec_bind (reset cur next [])
          intro done after
          apply (WP.spec_ok _).mpr
          simp only [outcome,valid,ite_eq_left tag,← value.2,ite_eq_left pass]
          refine ⟨v,rfl,rfl,?_,?_⟩
          · rwa [value.1] at after
          · exact congrArg₂ List.append log calls
        · rename_i fail
          apply (WP.spec_ok _).mpr
          simp only [outcome,valid,ite_eq_left tag,← value.2,ite_eq_right fail]
          exact ⟨rfl,stored,congrArg₂ List.append log calls⟩
    · rename_i bad
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj result
      apply (WP.spec_ok _).mpr
      simp only [outcome,valid,ite_eq_right bad]
      exact ⟨rfl,stored,congrArg (· ++ queries b 1) log⟩


end Ironwood.Verifier.Rust.FieldTrial
