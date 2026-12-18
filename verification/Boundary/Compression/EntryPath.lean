import Boundary.Compression.Streaming

/-! Locate the two entry families by depth in the CV chain. Unrelated
and repeated calls never contribute to this depth. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open Drift FiatShamir.Blake3 Ironwood.Commitment FieldStream
open scoped Classical
set_option maxHeartbeats 600000

variable {d : Digest} {l : History} {f : Channel.Table} {x : Security.Public}
  {r : Verifier.Recovery.FirstCommitment} {v : Entry.Values}

def initialKeys (f : Channel.Table) (d : Digest) (x : Security.Public) (r : Verifier.Recovery.FirstCommitment)
    (v : Entry.Values) :=
  (Entry.headPath f d x r).2 ++ [key (Entry.parent f d x r) 0] ++ (Entry.childPath f d x r v).2

theorem entry_paths (seen : ∀ k ∈ Entry.prelude f d x r v, l.lookup k = some (f k)) :
    Path d l (Entry.parent f d x r).1 (Entry.headPath f d x r).2 ∧
    Path d l (Entry.childPath f d x r v).1 (initialKeys f d x r v) := by
  let a : Key := (d,Header.blocks x r 0,0,64,16)
  let b : Key := ((f a).1,Header.blocks x r 1,0,64,16)
  let c : Key := ((f b).1,Header.blocks x r 2,0,64,16)
  let p := key (Entry.parent f d x r) 0
  have head : ∀ k ∈ [a,b,c], l.lookup k = some (f k) :=
    fun k hk => seen k (List.mem_append_left _ (List.mem_append_left _ hk))
  have first : Path d l (f c).1 [a,b,c] :=
    .step (.step (.step .start (head a (by simp))) (head b (by simp))) (head c (by simp))
  have zero := seen p (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩)))
  exact ⟨first,.step first zero⟩

theorem Path.depth {cv : Digest} {keys : List Key} {e : Drift.Entry Answer} {t : History}
    (path : Path d (l ++ [e] ++ t) cv keys) (same : e.input.1 = cv)
    (good : ¬Entry.Bad d (l ++ [e] ++ t)) :
    (ancestry l e.input.1).2.length = keys.length := by
  rw [← same] at path
  rw [(path.before good).1]

end Ironwood.Boundary.Simulator
