import Rust.Absorption
import Boundary.Transcript

/-! A verifier position trial. Compose the extracted verification and
cursor routines, interpreting the compression calls against one table.
The trace includes calls on rejected candidates. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Framing
open Aeneas Aeneas.Std Result ControlFlow WP epoch_joinsplit.transcript
open Ironwood.Boundary.Channel Ironwood.Verifier.Rust.Positions
open Ironwood.Security (Key Digest)
open Ironwood.Boundary.Counters (group Block)
open Ironwood.Verifier.Query (tag draw blocks)
set_option maxHeartbeats 1500000

abbrev PositionsResult (T : Type) := core.result.Result T ChannelError
abbrev Check := core.ops.function.FnMut (List Key) (CV × Buffer × U32)
  (PositionsResult (CV × List Usize))

variable (f : Boundary.Channel.Table) (bits k : Usize)

-- Mirrors the closure in verify_from_nonce for Exchange::positions.
def checkOnce (arg : CV × Buffer × U32) :
    Result (PositionsResult (CV × List Usize) × List Key) := do
  let b : Block := (digest arg.1,readBlock arg.2.1)
  let (x,calls) ← sample (oracle f b) [] arg.2.2 bits k
  let status := match x with
    | none => core.result.Result.Err ChannelError.InvalidPowNonce
    | some (_,none) => .Err ChannelError.ChallengeRejected
    | some (cv,some xs) => .Ok (cv,xs)
  ok (status,squeezeKeys b calls)

def check : Check :=
  ⟨⟨fun _ arg => do let (status,_) ← checkOnce f bits k arg; ok status⟩,
    fun prior arg => do
      let (status,calls) ← checkOnce f bits k arg
      ok (status,prior ++ calls)⟩

variable (enough : k.val ≤ 2^bits.val)

def expected (b : Block) (small : bits.val < 32) :=
  (draw (by omega : bits.val ≤ 64) k.val ((group f).1 b)).map fun p => (p.1,wire small p.2)

def queries (b : Block) (small : bits.val < 32) :=
  positionKeys f (by omega : bits.val ≤ 64) k.val b

def rejected (b : Block) :=
  if tag ((group f).1 b) = 0 then ChannelError.ChallengeRejected else ChannelError.InvalidPowNonce

def Decision (b : Block) (small : bits.val < 32) (x : PositionsResult (CV × List Usize)) :=
  match x with
  | .Err err => expected f bits k b small = none ∧ err = rejected f b
  | .Ok (cv,xs) => expected f bits k b small = some (digest cv,xs)

include enough in
theorem check_eq (cv : CV) (w : Buffer) (prior : List Key) (small : bits.val < 32) :
    let b : Block := (digest cv,readBlock w)
    (check f bits k).call_mut prior (cv,w,18#u32) ⦃ p =>
      Decision f bits k b small p.1 ∧ p.2 = prior ++ queries f bits k b small ⦄ := by
  intro b
  simp only [check,checkOnce]
  rw [Std.bind_assoc]
  apply WP.spec_bind (sample_eq _ _ _ (provides f b) bits k small enough)
  rintro ⟨x,cs⟩ ⟨out,test,used⟩
  dsimp only at out test used
  change selected x = expected f bits k b small at out
  cases x with
  | none =>
    have miss := test.mp rfl
    simp [Decision,queries,positionKeys,rejected,miss,← out,selected,used,b] at *
  | some pair =>
    obtain ⟨value,_|xs⟩ := pair <;> simp only [reduceCtorEq,false_iff,not_not] at test <;>
      simp [Decision,queries,positionKeys,rejected,test,← out,selected,used,b] at *

abbrev Reply := PositionsResult (List Usize) × ChainedChannel × List Key × List Key

/-- The argument bound and tag width are fixed by RSM2 for all three stages. -/
def verify (s : State) (c : ChainedChannel) (n : U64) : Result Reply :=
  channel.ChainedChannel.verify (compress f) (check f bits k)
    c n 18#u32 4294967296#u64 s.calls []

def status (s : State) (n : U64) (small : bits.val < 32) (r : Reply) : Prop :=
  if n.val ≥ 2^32 then
    r.1 = .Err .NonceOutOfBounds ∧ Stored s r.2.1 ∧ r.2.2 = (s.calls,[])
  else
    let t := prepare f s 18
    let b := block t 18 n.bv
    r.2.2 = (t.calls,queries f bits k b small) ∧
      match r.1 with
      | .Err err =>
        expected f bits k b small = none ∧ err = rejected f b ∧ Stored t r.2.1
      | .Ok xs => ∃ next, expected f bits k b small = some (next,xs) ∧
          Stored (empty next (t.calls ++ r.2.2.2)) r.2.1

include enough in
theorem verify_eq {s : State} {c : ChainedChannel} (h : Stored s c)
    (n : U64) (small : bits.val < 32) :
    verify f bits k s c n ⦃ r => status f bits k s n small r ⦄ := by
  simp only [verify,channel.ChainedChannel.verify,channel.ChainedChannel.checked_block,
    ite_eq_right (by decide : (18#u32) ≠ 0#u32),
    ite_eq_left (by decide : (18#u32) > 0#u32)]
  split
  · rename_i large
    have ge : n.val ≥ 2^32 := large
    simp only [bind_ok]
    apply (WP.spec_ok _).mpr
    rw [status,ite_eq_left ge]
    exact ⟨rfl,h,rfl⟩
  · rename_i lt
    have bound : ¬ n.val ≥ 2^32 := lt
    rw [Std.bind_assoc]
    apply WP.spec_bind (prepare_eq f h 18#u32)
    rintro ⟨⟨cv,w⟩,next,cs⟩ ⟨⟨stored,log⟩,cvEq,loaded⟩
    dsimp only at stored log cvEq loaded
    erw [Std.bind_assoc]
    apply WP.spec_bind (read_tagged loaded n)
    intro final msg
    erw [bind_ok]
    apply WP.spec_bind (check_eq f bits k enough cv final [] small)
    rintro ⟨x,keys⟩ ⟨dec,calls⟩
    dsimp only at dec calls
    have same : (digest cv,readBlock final) = block (prepare f s 18) 18 n.bv := by
      rw [cvEq,msg]; rfl
    rw [same] at dec calls
    rw [List.nil_append] at calls
    cases x with
    | Err e =>
      apply (WP.spec_ok _).mpr
      rw [status,ite_eq_right bound]
      exact ⟨Prod.ext log calls,dec.1,dec.2,stored⟩
    | Ok p =>
      obtain ⟨newCV,xs⟩ := p
      apply WP.spec_bind (reset next newCV ((prepare f s 18).calls ++ keys))
      intro done after
      apply (WP.spec_ok _).mpr
      rw [status,ite_eq_right bound]
      exact ⟨Prod.ext log calls,digest newCV,dec,after⟩

def output (r : Reply) : Option (Digest × List Usize) :=
  match r.1 with
  | .Err _ => none
  | .Ok xs => some (digest r.2.1.cv,xs)

def calls (r : Reply) := r.2.2.1 ++ r.2.2.2

theorem status_cost {s : State} {n : U64} {small : bits.val < 32} {r : Reply}
    (agrees : status f bits k s n small r) :
    (calls r).length ≤ s.calls.length + 10 := by
  unfold status at agrees
  unfold calls
  split at agrees
  · simp [agrees.2.2]
  · have prep : (prepare f s 18).calls.length ≤ s.calls.length + 1 := by
      unfold prepare
      split <;> simp [compressBuffer,resume,empty]
    have nine (x : Block) : (queries f bits k x small).length ≤ 9 := by
      simp only [queries,positionKeys,squeezeKeys,List.length_map,List.length_range]
      exact (Query.range _ _ _).2
    rw [agrees.1,List.length_append]
    exact (Nat.add_le_add prep (nine _)).trans (by omega)

open Ironwood.Boundary

theorem status_game {s : State} {n : U64} {small : bits.val < 32} {r : Reply}
    (agrees : status f bits k s n small r) {l : DriftLab.Log Raw.O}
    (valid : Sampling.Consistent f l) :
    let game := positionGame (by omega : bits.val ≤ 64) k.val n.bv s
    let played := Ironwood.Table.play f (Raw.program game) (log f l s.calls)
    (log f l (calls r),output r) =
      (played.1,played.2.map fun p => (p.1,wire small p.2)) := by
  dsimp only
  rw [position_eq f _ _ _ _ valid]
  unfold status at agrees
  rw [show n.bv.toNat = n.val by rfl]
  split at agrees
  · rename_i ge
    simp only [ite_eq_left ge,calls,agrees.2.2,List.append_nil,output,agrees.1,Option.map_none]
  · rename_i lt
    simp only [ite_eq_right lt,calls,agrees.1,output]
    have result := agrees.2
    split
    · rename_i e he
      rw [he] at result
      exact Prod.ext rfl result.1.symm
    · rename_i xs hx
      rw [hx] at result
      obtain ⟨cv,eq,stored⟩ := result
      rw [stored.cv]
      exact Prod.ext rfl eq.symm

-- The proof instrumentation records the keys. The production channel
-- carries just the chaining value, 64 bytes and the current buffer length.
def run (c : ChainedChannel) (incoming : Slice U8) (n : U64) (prior : List Key) :
    Result Reply := do
  let (next,seen) ← channel.ChainedChannel.absorb (compress f) c incoming prior
  channel.ChainedChannel.verify (compress f) (check f bits k)
    next n 18#u32 4294967296#u64 seen []

include enough in
/-- Agreement on the entire ordered first-answer log, even if the attacker
queried the final counter first. All compression inputs come from Rust's
buffer and inserted nonce. A failed check still contributes its trace. -/
theorem game {s : State} {c : ChainedChannel} (h : Stored s c)
    (incoming : Slice U8) (n : U64) (small : bits.val < 32)
    {l : DriftLab.Log Raw.O} (valid : Sampling.Consistent f l) :
    let next := positionGame (by omega : bits.val ≤ 64) k.val n.bv
    let g := receive next s (bytes incoming.val)
    let played := Ironwood.Table.play f (Raw.program g) (log f l s.calls)
    run f bits k c incoming n s.calls ⦃ r =>
      (log f l (calls r),output r) = (played.1,played.2.map fun p => (p.1,wire small p.2)) ∧
      status f bits k (absorb f s (bytes incoming.val)) n small r ∧
      (calls r).length ≤ (absorb f s (bytes incoming.val)).calls.length + 10 ⦄ := by
  dsimp only
  rw [receive_eq f _ _ _ valid]
  unfold run
  apply WP.spec_bind (absorb_eq f h incoming)
  rintro ⟨next,seen⟩ ⟨rep,eq⟩
  dsimp only at rep eq
  subst seen
  apply WP.spec_mono (verify_eq f bits k enough rep n small)
  intro r agrees
  exact ⟨status_game f bits k agrees valid,agrees,status_cost f bits k agrees⟩

end Ironwood.Verifier.Rust.Framing
