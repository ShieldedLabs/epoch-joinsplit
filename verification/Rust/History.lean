import Rust.OuterFields

/-! The game starts a new local transcript at a squeeze. The Rust oracle
continues to record calls. Reconcile these representations by prepending
the prior calls, without changing the chaining value or the pending bytes. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Wire
variable {origin : ByteArray}
open Aeneas Aeneas.Std Result
open epoch_joinsplit epoch_joinsplit.field.gf128
open Ironwood.Boundary Channel
open Ironwood.Security (Key Game)
open EntryCodec (Live)
set_option maxHeartbeats 600000

def prepend (prior : List Key) (s : State) := {s with calls := prior ++ s.calls}

theorem absorb_prepend (f : Table) (prior : List Key) (s : State) (xs : Bytes) :
    absorb f (prepend prior s) xs = prepend prior (absorb f s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have feed_eq : feed f (prepend prior s) x = prepend prior (feed f s x) := by
      by_cases full : s.pending.length = 64
      · simp [feed,room,prepend,full,compressBuffer,resume,empty,input,List.append_assoc]
      · simp [feed,room,prepend,full]
    change absorb f (feed f (prepend prior s) x) xs = prepend prior (absorb f (feed f s x) xs)
    rw [feed_eq,ih]

def Following (prior : List Key) (state : State) (c : Live) :=
  Framing.Stored state c.channel ∧ c.oracle = prior ++ state.calls

theorem following_iff {prior : List Key} {s : State} {c : Live} :
    Following prior s c ↔ First.Tracks (prepend prior s) c := by
  constructor <;> rintro ⟨h,calls⟩ <;> exact ⟨⟨h.bound,h.cv,h.len,h.data⟩,calls⟩

theorem following_fields {r w} (aligned : Aligned origin r w) (f : Table)
    {prior : List Key} {state : State} {c : Live} (tracked : Following prior state c)
    (n : Usize) {v : alloc.vec.Vec F128} {next : codec.WireReader} {after : Live}
    (run : outer.exchange.read_and_observe_fields (First.methods f) r c n =
      ok (.Ok v,next,after)) :
    ∃ x u, w.take n.val = some (x,u) ∧ v.val = List.ofFn x ∧ Aligned origin next u ∧
      Following prior (absorb f state (Entry.fields (List.ofFn x))) after := by
  obtain ⟨x,u,read,data,moved,seen⟩ := Wire.receive aligned f (following_iff.mp tracked) n run
  rw [absorb_prepend] at seen
  exact ⟨x,u,read,data,moved,following_iff.mpr seen⟩

/-- After the tree queries, resume the partially filled channel at the
new history. Only the bytes and chaining value affect future requests. -/
theorem receive_reset {X : Type} (go : State → Game X)
    (same : ∀ s calls, go {s with calls := calls} = go s)
    (s : State) (calls : List Key) (xs : Bytes) :
    Channel.receive go {s with calls := calls} xs = Channel.receive go s xs := by
  induction xs generalizing s calls with
  | nil => exact same s calls
  | cons x xs ih =>
    rw [Channel.receive, Channel.receive]
    by_cases full : s.pending.length = 64
    · simp only [full,ite_true]
      apply congrArg (Ironwood.Security.Game.ask (input s))
      funext a
      exact ih {resume s a with pending := [x]} (calls ++ [input s])
    · simp only [full,ite_false]
      exact ih {s with pending := s.pending ++ [x]} calls

end Ironwood.Verifier.Rust.Wire
