import Security.Verifier
import Boundary.Compression.Matched

/-! Complete the final first-answer log once and replay both participants
against that table. Entries used in the run cannot depend on the default
value, including when verifier calls repeat earlier adversary calls. -/
noncomputable section
namespace Ironwood.Boundary
open Drift
open scoped Classical

theorem Executes.prefix {Q X : Type} {O : Q → Type} [DecidableEq Q] {h l : Log O}
    {g : Algo O X} {x : X} (path : Executes g h l x) : h <+: l := by
  induction path with
  | done => exact List.prefix_refl _
  | hit _ _ ih => exact ih
  | miss _ _ ih => exact (List.prefix_append ..).trans ih

variable {f : Channel.Table} {l m : Speculation.RawLog}

theorem Sampling.Consistent.before (ok : Sampling.Consistent f l) (pre : m <+: l) :
    Sampling.Consistent f m := by
  obtain ⟨t,rfl⟩ := pre
  intro k a seen
  apply ok
  rw [Log.lookup_append,seen]
  rfl

theorem Executes.play {X : Type} {x : X} {g : Algo Raw.O X}
    (path : Executes g m l x) (ok : Sampling.Consistent f l) :
    Drift.Table.play f g m = (l,x) := by
  induction path with
  | done => rfl
  | hit seen _ ih => rw [Drift.Table.play,seen]; exact ih ok
  | @miss k next h l a x fresh rest ih =>
    have eq : a = f k := ok.before rest.prefix k a (by
      rw [Log.lookup_append,fresh]; simp [Log.lookup])
    subst a
    rw [Drift.Table.play,fresh]
    exact ih ok

theorem Entry.completion (l : Speculation.RawLog) :
    Sampling.Consistent (Entry.table (Raw.history l)) l := by
  intro k a hit
  rw [Entry.table,← Raw.same,hit]
  rfl

namespace Simulator

variable {domain : Security.Digest} {plan : Schedule domain} {h : Online.Log} {c : Codec}

/-- A second completion exposes the privately assigned unrevealed
coordinates for analysis. Both completions give the same actual run. -/
theorem Walk.consistent (walk : Walk plan.rule l h c) :
    Sampling.Consistent (applyTable c (Entry.table (Raw.history (Online.raw h)))) l := by
  intro k a seen
  rw [← walk.projection,mapped] at seen
  obtain ⟨y,hit,eq⟩ := Option.map_eq_some_iff.mp seen
  rw [applyTable,Entry.table,← Raw.same,hit,Option.getD_some,eq]

variable {v : Security.Verify} {u : Security.Setup} {q : ℕ}
    {a : Security.Game (Security.Public × Security.Proof)} {z : View}

theorem played (limits : Security.VerifierLimits v u) (cap : a.within q)
    (small : q + Security.verifierCalls < 2^128)
    (real : faithful (program plan.rule v u a) domain h z) :
    let l := Raw.entries z.log
    l.length < 2^128 ∧ ¬Entry.Bad domain l ∧ (∃ c, Walk plan.rule l h c) ∧
      ∃ m : Speculation.RawLog, m <+: l ∧ m.length ≤ q ∧
        ∀ f : Channel.Table, Sampling.Consistent f l →
          Drift.Table.play f (Raw.program a) [] = (m,z.x,z.proof) ∧
          Drift.Table.play f (Raw.program (v u z.x z.proof)) m = (l,z.accepted) := by
  obtain ⟨run,len,good,walk⟩ := from_program limits cap small real
  obtain ⟨m,⟨x,π⟩,pre,post⟩ := run.bind
  obtain ⟨w,b,check,out⟩ := post.bind
  cases out
  exact ⟨len,good,walk,m,check.prefix,by simpa using length cap pre,
    fun _ ok => ⟨pre.play (ok.before check.prefix),check.play ok⟩⟩

end Simulator
end Ironwood.Boundary
