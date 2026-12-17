import Boundary.Compression.Assignment

/-! Supply the agreement hypothesis of position replay from the ordered
calls and the interpreter. No lookup of unconsumed counters is required. -/
noncomputable section
namespace Ironwood.Boundary.PositionSwap
open DriftLab Simulator Outer.Link Verifier.Query
open scoped Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 6000

variable {b k : ℕ} (hb : b ≤ 64) [Nonempty (Fin k ↪ Candidate b)]
    (block : FieldStream.Block) (q : Simulator.Request) (ne : q.1 ≠ .raw)
    (np : ∀ s, q ≠ pinRequest s) (ni : ∀ s p a, q ≠ initialRequest s p a)
    (e : Online.Oracle q ≃ Reservation (Candidate b) k)

def ticket : Ticket block :=
  Ticket.ofSplit block q ne np ni (split hb) (by decide) (local_split hb)
    ((sample_uniform hb).comp (Uniform.equiv e))

theorem assigned {f : Channel.Table} {m l : Speculation.RawLog} {h : Online.Log}
    {d : Security.Digest} {select : Select} {c : Simulator.Codec} {prior : List Security.Key}
    (walk : Walk (dispatch d select) l h c)
    (names : UniqueAt select l h block q)
    (hit : Recognized d select l h block (ticket hb block q ne np ni e))
    (ok : Sampling.Consistent f m)
    (cut : Channel.log f m (prior ++ Channel.positionKeys f hb k block) <+: l) :
    ∃ y, h.lookup q = some y ∧
      observed hb f block (e y) (Entry.table (Raw.history (Online.raw h))) := by
  have seen (i : Fin 9) (lt : i.val < blocks hb k ((Counters.group f).1 block)) :
      l.lookup (FieldStream.key block i.val) = some (f (FieldStream.key block i.val)) := by
    obtain ⟨w,rfl⟩ := cut
    rw [Log.lookup_append,Channel.logged f ok (k := FieldStream.key block i.val)
      (cs := prior ++ Channel.positionKeys f hb k block) (List.mem_append_right _
      (List.mem_map.mpr ⟨i.val,List.mem_range.mpr lt,rfl⟩))]
    rfl
  have zero := seen 0 (Verifier.Query.range _ _ _).1
  have used := present.mpr ⟨_,Log.mem_of_lookup zero,family_key ..⟩
  obtain ⟨y,read,same⟩ := walk.assigned names hit used
  refine ⟨y,read,?_⟩
  intro i lt
  have eq := Walk.consistent (plan := schedule d select) walk _ _ (seen i lt)
  unfold applyTable at eq
  rw [same _ (family_key ..)] at eq
  exact eq

end Ironwood.Boundary.PositionSwap
