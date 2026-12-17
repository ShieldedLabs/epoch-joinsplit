import Boundary.Compression.Retained
import Boundary.Compression.OuterNames

/-! An online selector interprets the CV chain ending at the pending
family. Every completed squeeze uses the private draw made at its first
counter. Rewinding never performs a new oracle query. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open DriftLab Security FieldStream Speculation
open scoped Classical
set_option maxHeartbeats 1050000
set_option maxRecDepth 5500

inductive Flow where
  | stop
  | absorb (next : Key → Flow)
  | draw (pick : (b : Block) → Ticket b)
      (next : ∀ b, Online.Oracle (pick b).query → Flow)

namespace Flow

def resume (h : Online.Log) (z : Flow) (k : Key) : Flow :=
  match z with
  | .stop => .stop
  | .absorb next => next k
  | .draw pick next =>
    let b := Counters.blockOf k
    match h.lookup (pick b).query with
    | none => .stop
    | some y => next b y

def current (b : Block) : Flow → Option (Ticket b)
  | .draw pick _ => some (pick b)
  | _ => none

abbrev Start := Public → Online.Stamp → Online.EntryPin → Entry.High → Flow

def loadEntry (start : Start) (h : Online.Log) (x : Public) (s : Online.Stamp)
    (v : Entry.Values) (b : Block) : Flow :=
  match h.lookup (pinRequest s) with
  | none => .stop
  | some points =>
    let p := Simulator.pin points v
    match h.lookup (initialRequest s p b) with
    | none => .stop
    | some a =>
      match Inner.Attempts.decode (a : Composition.Draw (masked b)) with
      | none => .stop
      | some high => start x s p high

/-- The first five CV-producing keys are three absorbed blocks and
counter zero twice. They determine the public input, root and answers.
The pin and packet point are recovered even from partial counter groups. -/
def beginAt (start : Start) (l : RawLog) (h : Online.Log) : List Key → Flow
  | [a,b,c,p,j] =>
    let (x,r) := Header.identify ![a.2.1,b.2.1,c.2.1,p.2.1]
    let s := stamp r (index l (Counters.blockOf p))
    let v := Entry.values ![a.2.1,b.2.1,c.2.1,p.2.1] j.2.1
    loadEntry start h x s v (Counters.blockOf j)
  | _ => .stop

def run (start : Start) (l : RawLog) (h : Online.Log) (ks : List Key) :=
  (ks.drop 5).foldl (resume h) (beginAt start l h (ks.take 5))

theorem snoc (start : Start) (l : RawLog) (h : Online.Log)
    {ks : List Key} (len : 5 ≤ ks.length) (k : Key) :
    run start l h (ks ++ [k]) = resume h (run start l h ks) k := by
  simp only [run,List.take_append_of_le_length len,List.drop_append_of_le_length len,
    List.foldl_append,List.foldl_cons,List.foldl_nil]

def allowed (l : RawLog) (b : Block) (q : Simulator.Request) :=
  namesInner q b ∧
  (∀ s p k, q = ⟨.bridge s p,k⟩ → ∀ f, Sampling.Consistent f l → Bridge.Names f k b) ∧
  ∀ f, Sampling.Consistent f l → (nameOf q).matches f b

def select (start : Start) : Select := fun l h b =>
  (current b (run start l h (ancestry l b.1).2)).filter fun t => decide (allowed l b t.query)

theorem labeled (start : Start) : Labeled (select start) := by
  intro l h b t hit
  exact (of_decide_eq_true (Option.filter_eq_some_iff.mp hit).2 : allowed l b t.query).1

theorem unique_bridge {l : RawLog} {h : Online.Log} {f : Channel.Table} {b : Block}
    {s : Online.Stamp} {p : Online.EntryPin} {k : Composition.Key}
    (start : Start) (ok : Sampling.Consistent f l) (name : Bridge.Names f k b) :
    UniqueAt (select start) l h b (Bridge.request s p k) := by
  intro m u g w pre _ picked eq
  have guard : allowed m g w.query := of_decide_eq_true (Option.filter_eq_some_iff.mp picked).2
  exact (guard.2.1 s p k eq f (ok.before pre)).unique name

theorem unique_outer {l : RawLog} {h : Online.Log} {f : Channel.Table} {b : Block}
    {q : Simulator.Request} (start : Start) (ok : Sampling.Consistent f l)
    (bound : nameOf q ≠ .free) (name : (nameOf q).matches f b) :
    UniqueAt (select start) l h b q := by
  intro m u g w pre _ picked eq
  have guard : allowed m g w.query := of_decide_eq_true (Option.filter_eq_some_iff.mp picked).2
  have other := guard.2.2 f (ok.before pre)
  rw [eq] at other
  exact Origin.unique bound other name

end Flow
end Ironwood.Boundary.Simulator
