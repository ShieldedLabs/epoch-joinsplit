import Boundary.Compression.OuterWindow
import Boundary.Compression.OuterAuth
import Boundary.Compression.OuterInterleave

/-! Authenticate from a live channel. Read the packed leaves first,
then hash the whole batch and all occupied levels. Once the root
matches, the exact consumed sibling prefix can enter the transcript. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Opening
open Drift Security Speculation Binary Ironwood.Inner
open Commitment (Layout)
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5500

variable {s : Outer.Schedule} (fmt : Layout (Cube s.shape.depth GF128))
    (root : Digest) (path : Binary.Path GF128 s.shape.depth 0)
    (pos : Fin s.queries ↪ s.Position) (y : Fin s.queries → GF128)
    {X : Type}

abbrev Continue (X : Type) := Channel.State → List Digest → WireIn → Game (Option X)

def check (ss : List Digest) (state : Channel.State) (w : WireIn) (next : Continue X) :
    Option Digest → Game (Option X)
  | none => .done none
  | some d => if d = root then next state ss (w.advance ss) else .done none

def authenticate (state : Channel.State) (w : WireIn) (next : Continue X) : Game (Option X) :=
  match w.take (s.queries * stride s) with
  | none => .done none
  | some (f,v) =>
    let ss := v.window (siblings pos)
    Channel.receive (fun u => Front.chain (check root ss u v next)
      (Tree.batch fmt path pos y (sent f) ss)) state (Entry.fields (List.ofFn f))

def price {s : Outer.Schedule} (fmt : Layout (Cube s.shape.depth GF128)) :=
  s.queries*stride s + (s.queries*fmt.blocks+s.logN*s.queries)

theorem within {q : ℕ} (state : Channel.State) (w : WireIn) {next : Continue X}
    (valid : state.pending.length ≤ 64)
    (cap : ∀ u ss v, u.pending.length ≤ 64 → ss.length ≤ s.logN*s.queries → (next u ss v).within q) :
    (authenticate fmt root path pos y state w next).within (price (s := s) fmt+q) := by
  dsimp only [authenticate]
  split
  · trivial
  rename_i f v _
  rw [price,Nat.add_assoc]
  refine Channel.receive_valid ?_ _ _ valid ?_
  · intro u fit
    apply Front.chain_cost (Tree.batch_cost _ _ _ _ _ _)
    rintro (_|d)
    · trivial
    rw [check]
    split
    · apply cap _ _ _ fit
      simp only [WireIn.window,List.length_ofFn]
      exact (min_le_left _ _).trans (short pos)
    · trivial
  · simp only [fields_len,List.length_ofFn]
    omega

variable {g : Context} {m : RawLog} {state : Channel.State} {w : WireIn}
    {next : Continue X} {z : X}

def Accepted (g : Context) (m : RawLog) (state : Channel.State)
    (next : Continue X) (z : X) : Prop :=
  ∃ (f : Fronts s) (ss : List Digest) (v : WireIn) (l : RawLog) (o : Commitment.Opening GF128 s),
    let t := Channel.absorb g.table state (Entry.fields (List.ofFn f))
    ss.length = siblings pos ∧
    (o.check fmt root path pos y).replay (Online.raw g.ideal) = some True ∧
    Channel.log g.table m t.calls <+: l ∧ Sampling.Consistent g.table l ∧
    Drift.Table.play g.table (Raw.program (next t ss v)) l = (g.raw,some z)

theorem accepted (ok : Sampling.Consistent g.table m)
    (run : Drift.Table.play g.table (Raw.program (authenticate fmt root path pos y state w next))
      (Channel.log g.table m state.calls) = (g.raw,some z)) :
    Accepted fmt root path pos y g m state next z := by
  dsimp only [authenticate] at run
  split at run
  · cases (show (none : Option X) = some z from congrArg Prod.snd run)
  rename_i f v _
  rw [Channel.receive_eq _ _ _ _ ok,Front.chain_play] at run
  let ss := v.window (siblings pos)
  let t := Channel.absorb g.table state (Entry.fields (List.ofFn f))
  let k := Channel.log g.table m t.calls
  let batch := Raw.program (Tree.batch fmt path pos y (sent f) ss)
  obtain ⟨l,d,auth⟩ : ∃ l d, Drift.Table.play g.table batch k = (l,d) := ⟨_,_,rfl⟩
  change Drift.Table.play g.table (Raw.program (check root ss t v next
    (Drift.Table.play g.table batch k).2)) (Drift.Table.play g.table batch k).1 = _ at run
  have pre := extends_log g.table batch k
  rw [auth] at pre run
  cases d with
  | none => cases (show (none : Option X) = some z from congrArg Prod.snd run)
  | some d =>
    dsimp only [check] at run
    split at run
    · rename_i same
      subst d
      have cut := extends_log g.table (Raw.program (next t ss (v.advance ss))) l
      rw [run] at cut
      obtain ⟨len,o,_,hit⟩ := Tree.batch_run fmt path pos y (sent f)
        (Channel.consistent _ ok _) auth cut
      exact ⟨f,ss,v.advance ss,l,o,len,hit,pre,g.consistent.before cut,run⟩
    · cases (show (none : Option X) = some z from congrArg Prod.snd run)

end Ironwood.Boundary.Simulator.Flow.Opening
