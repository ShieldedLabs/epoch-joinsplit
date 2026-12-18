import Boundary.Compression.Remaining

/-! Instantiate the reduction up to the post-mask callback. No
independent entry, driver, or bridge-replay assumptions remain. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Machine
open Drift Security FieldStream Speculation Ironwood.Inner Ironwood.Privacy
open scoped Classical
set_option maxHeartbeats 1120000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 6000

private theorem consistent {f : Channel.Table} {m l : RawLog} {p : Game Bool}
    (ok : Sampling.Consistent f m) (run : Drift.Table.play f (Raw.program p) m = (l,true)) :
    Sampling.Consistent f l := by
  induction p generalizing m with
  | done x =>
    have e : (m,x) = (l,true) := run
    exact (Prod.mk.inj e).1 ▸ ok
  | ask k next ih =>
    rw [Sampling.ask _ _ _ _ ok] at run
    exact ih _ (Sampling.kept _ ok _) run

variable {layout : Public → Composition.Layout} {finish : Tail} {u : Security.Setup}
    {seed : Security.Setup → Digest} {cont : Outer}
variable {C : R1CS.ChipCircuit} (dims : Dimensions C)

theorem continues (sound : Sound (binary dims) layout finish u seed cont) :
    Continues (reader (binary dims) finish seed) dims layout (verifier (binary dims) finish seed)
      u (schedule (seed u) (select (driver (binary dims) cont))) := by
  intro f m l x π trace h c prior play engine_ok _ walk len good _
  let d := seed u
  obtain ⟨a,parse,raw⟩ := parsed d x f (binary dims) finish u play
  have consistent : Sampling.Consistent f l := by
    exact consistent prior play
  let g : Context := ⟨d,driver (binary dims) cont,l,h,f,branch f d x a.commitment l,
    pin (Front.here d x a f) a.answers,⟨c,walk⟩,good,consistent⟩
  obtain ⟨_,bs,t,p,front⟩ := Front.replays (g := g) (cont := cont) prior raw len rfl rfl rfl
  let cv := finalCV f bs
  let arg := data d x a f (binary dims) cv t
  obtain ⟨live,ok,run⟩ := front.rest
  obtain ⟨z,used,done⟩ := Tail.consumed (input := arg) (finish := finish) (u := u) ok run
  obtain ⟨o,closed⟩ := sound g arg p z rfl rfl len rfl rfl rfl front.matched.entry live ok used
  have tag := (Front.enters _ _ _ _ _ _ prior raw).1
  have record_eq := verified d x a f (binary dims) cv t (finish := finish) (u := u) (z := z)
    parse tag front.reader front.valid done
  have same : trace = record d x a f (binary dims) cv t z :=
    Option.some.inj (engine_ok.symm.trans record_eq)
  subst trace
  refine ⟨model (binary dims) g.pin x a bs t o,?_⟩
  have eq := agreement (g := g) (bs := bs) (t := t) (a := a) (x := x) rfl rfl closed
  erw [eq]
  obtain ⟨stamp,first,_,outer,exits⟩ := closed
  have bridge := front.bridge
  have pin_eq : (⟨g.pin.points,o.first.1⟩ : Online.EntryPin) = g.pin := by rw [first]
  refine ⟨?_,?_,?_,?_,outer,fun col found => congrArg some (exits col found)⟩
  all_goals
    simp only [Composition.Transcript.innerKey,Composition.Transcript.bridgeKey,
      Composition.Transcript.pin]
    erw [stamp,pin_eq]
  · exact front.replay
  · exact bridge.response
  · exact bridge.mix
  · exact bridge.mask

def simulation (cert : Recovery.Certificate C) {q : ℕ}
    (bound : Tail.Bounded finish u)
    (sound : Sound (binary dims) layout finish u seed cont)
    (small : q + verifierCalls < 2^128)
    (addr : Addresses) (offsets : ∀ x, addr = Composition.Layout.privateAt (layout x))
    (a : Game (Public × Proof)) (cap : a.within q) :
    Simulation dims cert (verifier (binary dims) finish seed) u q
      (backwardDecoder dims cert addr (reader (binary dims) finish seed).reader) a :=
  lower (reader (binary dims) finish seed) dims cert layout _ u
    (schedule (seed u) (select (driver (binary dims) cont)))
    (limits _ _ _ _ bound) small addr offsets (implements _ _ _ _)
    (continues dims sound) a cap

end Ironwood.Boundary.Simulator.Flow.Machine
