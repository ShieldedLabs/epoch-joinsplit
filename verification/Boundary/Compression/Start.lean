import Boundary.Compression.Cursor

/-! Start the post-entry selector at the CV of the first packet draw.
The five chain keys determine the public data at every later cut. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open Drift Security FieldStream Speculation
open scoped Classical
set_option maxHeartbeats 380000
set_option maxRecDepth 6000

def base (f : Channel.Table) (d : Digest) (x : Public) (r : Verifier.Recovery.FirstCommitment)
    (v : Entry.Values) (n : BitVec 64) :=
  initialKeys f d x r v ++ [key (Entry.child f d x r v n) 0]

variable {d : Digest} {r : Verifier.Recovery.FirstCommitment} {start : Start} {f : Channel.Table} {x : Public} {v : Entry.Values}
    {n : BitVec 64} {l m : RawLog} {h u : Online.Log} {c : Codec}

theorem initial :
    run start m u (base f d x r v n) =
      loadEntry start u x (branch f d x r m) v (Entry.child f d x r v n) := by
  let hd := ![Header.blocks x r 0,Header.blocks x r 1,Header.blocks x r 2,Header.blocks x r 3]
  have head : ![Header.blocks x r 0,Header.blocks x r 1,Header.blocks x r 2,
      Header.blocks x r 3] = Header.blocks x r := by funext j; fin_cases j <;> rfl
  let bs := ![Header.blocks x r 0,Header.blocks x r 1,Header.blocks x r 2,
    Header.blocks x r 3]
  have body : Entry.values bs (Entry.lastBlock v n) = v := by
    funext j
    fin_cases j <;> rfl
  change loadEntry start u (Header.identify hd).1 (stamp (Header.identify hd).2
    (index m (Entry.parent f d x r))) (Entry.values bs (Entry.lastBlock v n)) (Entry.child f d x r v n) = _
  unfold hd
  rw [head,Header.identify_blocks,body]
  rfl

theorem Prior.pin {ks : List Key} (past : Prior d start l h ks m u)
    (fits : l.length < 2^128) (good : ¬Entry.Bad d l)
    (seen : Observed f x r v d l)
    (key_mem : key (Entry.parent f d x r) 0 ∈ ks)
    (read : h.lookup (pinRequest (branch f d x r l)) = some (points f d x r)) :
    branch f d x r m = branch f d x r l ∧
    u.lookup (pinRequest (branch f d x r l)) = some (points f d x r) := by
  have used := past.used key_mem
  obtain ⟨a,prev⟩ := past.walk
  obtain ⟨tail,rfl⟩ := past.pre
  have size : m.length < 2^128 := by simp only [List.length_append] at fits; omega
  obtain ⟨p,hit,_⟩ := Walk.reserved (plan := schedule d (select start)) f x r v prev
    size good seen used
  unfold branch at read ⊢
  rw [stable_index used] at read ⊢
  obtain ⟨w,eq⟩ := past.sub
  rw [← eq,Log.lookup_append,hit] at read
  exact ⟨rfl,hit.trans read⟩

def Pinned (d : Digest) (start : Start) (l : RawLog) (h : Online.Log)
    (s : Online.Stamp) (p : Online.EntryPin) (ks : List Key) :=
  ∀ m u, Prior d start l h ks m u → u.lookup (pinRequest s) = some p.points

theorem Pinned.extend {ks js : List Key} {s : Online.Stamp} {p : Online.EntryPin}
    (root : Pinned d start l h s p ks) : Pinned d start l h s p (ks ++ js) :=
  fun m u past => root m u (past.weaken (List.sublist_append_left ..))

theorem started {cv : Digest} {high : Entry.High}
    (walk : Walk (follow d start) l h c)
    (fits : l.length < 2^128) (good : ¬Entry.Bad d l)
    (seen : Observed f x r v d l)
    (zero : l.lookup (key (Entry.child f d x r v n) 0) =
      some (f (key (Entry.child f d x r v n) 0)))
    (entry : Matched f d x r v n l h (some (cv,points f d x r,high))) :
    let s := branch f d x r l
    let p := pin (points f d x r) v
    let ks := base f d x r v n
    At d start l h (f (key (Entry.child f d x r v n) 0)).1 ks (start x s p high) ∧
    Pinned d start l h s p ks := by
  intro s p ks
  have parent : key (Entry.parent f d x r) 0 ∈ ks :=
    List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_singleton_self _)))
  have read := entry.entry
  rw [Outer.Family.lookup] at read
  refine ⟨⟨Path.step (k := key (Entry.child f d x r v n) 0) (entry_paths seen).2 zero,
    le_rfl,?_⟩,fun _ _ past => (past.pin fits good seen parent read).2⟩
  intro m u past
  obtain ⟨same,early⟩ := past.pin fits good seen parent read
  obtain ⟨z,hit,result,_⟩ := entry.trial
  rw [Outer.Family.lookup] at hit
  obtain ⟨a,prev⟩ := past.walk
  have prior := walk.retained (labeled start) prev past.sub past.pre hit
    (b := Entry.child f d x r v n) rfl
    (past.used (List.mem_append_right _ (List.mem_singleton_self _)))
  obtain ⟨y,pass,eq⟩ := Option.map_eq_some_iff.mp result.symm
  have decoded := pass.trans (congrArg some (congrArg (fun b => b.2.2) eq))
  rw [initial,same,loadEntry,early]
  dsimp only
  erw [prior]
  dsimp only
  erw [decoded]

end Ironwood.Boundary.Simulator.Flow
