import Boundary.Compression.Completion
import Boundary.Compression.PositionReplay

/-! Dispatch after the entry draws. The selector sees the preceding
logs and a squeeze family, never the pending answer or counter number.
A ticket fixes one ideal name and one local replacement. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open DriftLab Security FieldStream Speculation
open scoped Classical BigOperators
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

structure Ticket (b : Block) where
  query : Request
  structured : query.1 ≠ .raw
  noPin : ∀ s, query ≠ pinRequest s
  noInitial : ∀ s p a, query ≠ initialRequest s p a
  encode : Online.Oracle query → Codec
  apart : ∀ y k, family k ≠ some b → encode y k = id
  law : ∀ test : Tape → ℝ,
    (𝔼 a, 𝔼 t : Tape, test (applyTable (encode a) t)) = 𝔼 t : Tape, test t

namespace Ticket
variable {b : Block} (t : Ticket b)

def ready (h : Online.Log) := ∀ s p, t.query.1 = .inner s p ∨ t.query.1 = .bridge s p →
  h.lookup (pinRequest s) = some p.points

def pay {h : Online.Log} (c : Codec) (fresh : h.lookup t.query = none) : Offer h c where
  query := t.query
  structured := t.structured
  fresh := fresh
  update y k := c k ∘ t.encode y k
  law test := t.law (fun u => test (applyTable c u))

theorem routed {h : Online.Log} {l : RawLog} {c : Codec}
    (fresh : h.lookup t.query = none) (ok : t.ready h) : Routed l h c b (t.pay c fresh) := by
  refine .later t.noPin t.noInitial ok ?_
  intro y k ne
  simp only [pay,t.apart y k ne,Function.comp_id]

def ofSplit {n : ℕ} {A R : Type} [Fintype A] [Nonempty A]
    (b : Block) (q : Request) (ne : q.1 ≠ .raw)
    (np : ∀ s, q ≠ pinRequest s) (ni : ∀ s p a, q ≠ initialRequest s p a)
    (e : Batch n ≃ A × R) (limit : n < 2^64) (locality : Local e)
    {f : Online.Oracle q → A} (draw : Uniform f) : Ticket b where
  query := q
  structured := ne
  noPin := np
  noInitial := ni
  encode y := install e identity b (f y)
  apart y k diff := untouched e identity b (f y) k fun _ eq => diff (eq ▸ family_key _ _)
  law test := (fromUniform (h := []) (c := identity) q ne rfl b e limit locality draw).law test

end Ticket

abbrev Select := RawLog → Online.Log → (b : Block) → Option (Ticket b)

variable (d : Digest) (select : Select)

def dispatch : Rule := fun l h c k =>
  if (ancestry l k.1).2.length ≤ 4 then entryRule d l h c k
  else do
    let b ← family k
    guard (index l b = l.length)
    let t ← select l h b
    guard (t.ready h)
    if fresh : h.lookup t.query = none then some (t.pay c fresh) else none

def schedule : Schedule d where
  rule := dispatch d select
  entry := by
    intro l h c k o early hit
    rwa [dispatch,ite_eq_left early]
  routed := by
    intro l h c k o picked
    rw [dispatch] at picked
    split at picked
    · exact (entryOnly d).routed picked
    cases hit : family k with
    | none => simp [hit] at picked
    | some b =>
      cases val : select l h b with
      | none => simp [hit,val,guard] at picked
      | some t =>
        by_cases first : index l b = l.length
        · by_cases ok : t.ready h
          · simp [hit,first,ok,val,guard,Option.bind] at picked
            obtain ⟨fresh,rfl⟩ := picked
            exact ⟨b,rfl,first,t.routed fresh ok⟩
          · simp [hit,first,ok,val,guard] at picked
        · simp [hit,first,guard] at picked

end Ironwood.Boundary.Simulator
