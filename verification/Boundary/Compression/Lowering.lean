import Security.Verifier
import Boundary.Compression.Completion

/-! Interface between table execution of the verifier and the online
simulation. The deterministic decoder reruns the engine on a completion
of the public log. It never receives the private interpretation. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open Drift Verifier.Recovery
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

structure Driver (S : Type) where
  engine : Security.Setup → Channel.Table → Engine S
  exit : S → Option Online.Exits

variable {S : Type} (driver : Driver S)

def Driver.reader : Reader (BitVec 128 × Online.Exits) := fun u x π l => do
  let t ← verify (driver.engine u (Entry.table l)) (Entry.words x) π
  return (t.frame.commitment.basis, ← driver.exit t.exit)

variable {C : R1CS.ChipCircuit} (dims : Dimensions C) (cert : Recovery.Certificate C)
    (layout : Security.Public → Composition.Layout) (domain : Security.Digest)
    (v : Security.Verify) (u : Security.Setup)

/-- A raw acceptance must have passed the parser and consumed the entry
trace. This condition does not refer to the ideal oracle. -/
def Implements :=
  ∀ (f : Channel.Table) (m l : Speculation.RawLog) (x : Security.Public) (π : Security.Proof),
    Sampling.Consistent f m → Drift.Table.play f (Raw.program (v u x π)) m = (l,true) →
    ∃ t, verify (driver.engine u f) (Entry.words x) π = some t ∧
      Channel.log f m (Entry.trace f domain x t.frame) <+: l

def interpretation (f : Channel.Table) (l : Speculation.RawLog) (x : Security.Public)
    (t : Trace S) (model : Interpretation S) : Interpretation S :=
  {model with
    stamp := fun _ => (branch f domain x t.frame.commitment l).state
    points := fun _ => points f domain x t.frame.commitment}

/-- Obligations after the first tagged draw. The entry lookup, the
statement choice, the tree projection, and backward extraction are
derived separately. -/
structure Suffix (h : Online.Log) (x : Security.Public) (t : Trace S)
    (z : Composition.Transcript) : Prop where
  inner : Composition.Replays (binary dims x) (Outer.Family.slice h z.innerKey)
    z.batch.response.plan z.labels
  respond : (Outer.Family.slice h z.bridgeKey).lookup (.respond z.batch.response.plan) =
    some z.batch.response.u
  mix : (Outer.Family.slice h z.bridgeKey).lookup (.mix z.batch.response) = some (z.batch.a,z.batch.d)
  mask : (Outer.Family.slice h z.bridgeKey).lookup (.mask z.batch z.nonce) = some (0,z.alpha)
  outer : z.outer.accepts (setup u z.outer.a) h
  exits : ∀ col, Outer.Terminal.reconstruct z.outer.z z.outer.last.1 = some col →
    driver.exit t.exit = some (z.outer.exits col)

variable {domain} (plan : Schedule domain)

def Continues :=
  ∀ (f : Channel.Table) (m l : Speculation.RawLog) (x : Security.Public) (π : Security.Proof)
    (t : Trace S) (h : Online.Log) (c : Codec),
    Sampling.Consistent f m → Drift.Table.play f (Raw.program (v u x π)) m = (l,true) →
    verify (driver.engine u f) (Entry.words x) π = some t →
    Channel.log f m (Entry.trace f domain x t.frame) <+: l →
    Walk plan.rule l h c → l.length < 2^128 → ¬Entry.Bad domain l →
    Matched f domain x t.frame.commitment t.frame.answers (Entry.nonce t.frame) l h
      (outcome f domain x t.frame.commitment t.frame.answers (Entry.nonce t.frame)) →
    ∃ model, Suffix driver dims u h x t
      (transcript (interpretation domain f l x t model) (binary dims x) (layout x) t)

theorem budget (q : ℕ) :
    let n : ℝ := q + Security.verifierCalls
    3*n*(n+1)/2^256 ≤ reserve (q + Security.verifierCalls) := by
  dsimp [reserve]
  push_cast
  gcongr
  norm_num

def lower {q : ℕ} (limits : Security.VerifierLimits v u)
    (small : q + Security.verifierCalls < 2^128)
    (addr : Addresses) (offsets : ∀ x, addr = Composition.Layout.privateAt (layout x))
    (run : Implements driver domain v u)
    (suffix : Continues driver dims layout v u plan)
    (a : Security.Game (Security.Public × Security.Proof)) (cap : a.within q) :
    Simulation dims cert v u q (backwardDecoder dims cert addr driver.reader) a where
  program := program plan.rule v u a
  choose := choose domain layout
  exception h z := ¬faithful (program plan.rule v u a) domain h z
  law := distribution plan.rule
  cost := cost plan.rule limits cap
  loss := (loss plan.rule limits cap domain).trans (budget q)
  replay := by
    intro h z _ ok accepted
    obtain ⟨len,good,⟨c,walk⟩,m,pre,_,exec⟩ := played (plan := plan) limits cap small (not_not.mp ok)
    let l := Raw.entries z.log
    let f := Entry.table z.log
    have back : Raw.history l = z.log := by simp [l,Raw.entries,Raw.history,Function.comp_def]
    have consistent : Sampling.Consistent f l := by
      unfold f
      exact back ▸ Entry.completion l
    have check := (exec f consistent).2
    rw [accepted] at check
    have prior := consistent.before pre
    obtain ⟨t,verified,cut⟩ := run f m l z.x z.proof prior check
    have entry := walk.matched f z.x t.frame.commitment t.frame.answers (Entry.nonce t.frame)
      len good prior ((Entry.nonce_lt t.frame).trans (by decide)) cut
    obtain ⟨model,rest⟩ := suffix f m l z.x z.proof t h c prior check verified cut walk len good entry
    let T := transcript (interpretation domain f l z.x t model) (binary dims z.x) (layout z.x) t
    have choice : chosen (choose domain layout) h T = (z.x,layout z.x) := entry.publicAt layout
    refine ⟨T,?_⟩
    rw [choice]
    refine ⟨rfl,accepts verified ⟨entry.entry,rest.inner,rest.respond,rest.mix,rest.mask,rest.outer⟩,?_⟩
    intro w found
    obtain ⟨col,_,exit,_⟩ := rest.outer.2.2.2
    apply backwardDecoder_eq dims cert (offsets z.x) exit _ _ found
    · unfold Driver.reader
      change (verify (driver.engine u f) (Entry.words z.x) z.proof).bind (fun t =>
        (driver.exit t.exit).bind fun z => some (t.frame.commitment.basis,z)) = _
      rw [verified,Option.bind_some]
      rw [rest.exits col exit]
      rfl
    · rw [Raw.treeCalls,← walk.tree]

end Ironwood.Boundary.Simulator
