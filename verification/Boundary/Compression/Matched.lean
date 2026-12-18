import Security.Verifier
import Boundary.Compression.Statement

/-! Replay of both entry draws from the interpreter's actual state.
The raw verifier may have made any consistent prior queries and may
continue after either success or rejection. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open Drift Security FieldStream Outer.Family Composition.Adaptive
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable (f : Channel.Table) (d : Digest) (x : Public) (r : Verifier.Recovery.FirstCommitment)
    (v : Entry.Values) (n : BitVec 64) (l : Speculation.RawLog) (h : Online.Log)

def outcome (f : Channel.Table) (d : Digest) (x : Public) (r : Verifier.Recovery.FirstCommitment)
    (v : Entry.Values) (n : BitVec 64) :=
  (Entry.run n f d (Entry.headerBytes x r) (Entry.answerBytes v)).2

structure Matched (result : Entry.Result) : Prop where
  bound : Entry.Bound f d x r v n l
  trees : Commitment.treeLog (Raw.entries (Raw.history l)) = Commitment.treeLog (Online.raw h)
  publicAt : ∀ layout : Public → Composition.Layout,
    let s := branch f d x r l
    let p := pin (points f d x r) v
    choose d layout (prior h s p) s p = (x,layout x)
  entry : (slice h (.first (branch f d x r l))).lookup .entry = some (points f d x r)
  trial :
    let b := Entry.child f d x r v n
    let p := points f d x r
    let s := branch f d x r l
    ∃ z : Batch 4, (slice h (.inner s (pin p v))).lookup (masked b) =
        some (Entry.trial z (label b)) ∧
      result = (Inner.Attempts.decode (Entry.trial z (label b))).map (fun y => ((z 0).1,p,y)) ∧
      ∀ i : Fin 5, l.lookup (key b i.val) = some (f (key b i.val)) → z i = f (key b i.val)

variable {d l h} {c : Codec} {m : Speculation.RawLog}

variable {plan : Schedule d}

theorem Walk.matched (walk : Walk plan.rule l h c)
    (fits : l.length < 2^128) (good : ¬Entry.Bad d l)
    (ok : Sampling.Consistent f m) (limit : n.toNat < 2^64-1)
    (cut : Channel.log f m (Entry.calls f d x r v n) <+: l) :
    Matched f d x r v n l h (outcome f d x r v n) := by
  have logged (k) (hk : k ∈ Entry.calls f d x r v n) : l.lookup k = some (f k) := by
    obtain ⟨t,rfl⟩ := cut
    rw [Log.lookup_append,Channel.logged f ok hk]
    rfl
  have seen : Observed f x r v d l := fun k hk =>
    logged k ((Entry.includes f d x r v n).subset hk)
  refine ⟨Entry.binding f d x r v n ok cut good,by rw [Raw.entries_history,walk.tree],
    walk.statement f x r v fits good seen _,?_,?_⟩
  · rw [Outer.Family.lookup]
    exact walk.pins f x r v fits good seen
  let b := Entry.child f d x r v n
  have frame := Entry.frames f d x r v n
  dsimp only at frame
  rw [ite_eq_right (not_le.mpr limit)] at frame
  unfold Entry.calls at logged
  rw [frame] at logged
  have zero : l.lookup (key b 0) = some (f (key b 0)) := by
    apply logged
    split
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩)
    · exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨z,read,same⟩ := walk.attempt f x r v n fits good seen zero
  dsimp only
  rw [Outer.Family.lookup]
  refine ⟨z,read,?_,same⟩
  rw [outcome,frame,Entry.decode]
  have first : z 0 = stream f b 4 0 := same 0 zero
  rw [first]
  split
  · rename_i pass
    rw [ite_eq_left pass] at logged
    have eq : z = stream f b 4 := by
      funext i
      exact same i (logged _ (List.mem_append_right _
        (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩)))
    rw [eq]
    rfl
  · rfl

theorem from_program {rule : Rule} {verify : Security.Verify} {u : Security.Setup} {q : ℕ}
    {a : Security.Game (Security.Public × Security.Proof)} {z : View}
    (limits : Security.VerifierLimits verify u) (cap : a.within q)
    (small : q + Security.verifierCalls < 2^128)
    (real : faithful (program rule verify u a) d h z) :
    let t := Raw.entries z.log
    Executes (Raw.run verify u a) [] t (z.x,z.proof,z.accepted) ∧ t.length < 2^128 ∧
      ¬Entry.Bad d t ∧ ∃ c, Walk rule t h c := by
  obtain ⟨run,good⟩ := real
  obtain ⟨u',⟨l,x,π,b⟩,path,done⟩ := run.bind
  cases done
  obtain ⟨raw,_,walk⟩ := execution _ (by simp [Tracks,Drift.Log.lookup]) Tally.empty
    (Nat.zero_le _) .start path
  dsimp only [view] at good ⊢
  rw [Raw.entries_history] at good ⊢
  exact ⟨raw,(raw_length limits cap raw).trans_lt small,good,walk⟩

end Ironwood.Boundary.Simulator
