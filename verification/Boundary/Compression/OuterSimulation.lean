import Security.Verifier
import Boundary.Compression.OuterBudget
import Boundary.Compression.OuterExit
import Boundary.Compression.TailReduction

/-! A decoder-indexed simulation for the raw streaming verifier.
No replay lemma, probability bound or private transcript is a parameter. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Pipe
open Drift Folding Security Speculation Ironwood.Inner Ironwood.Outer Binary
open scoped Classical
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 7700

variable (circ : Public → Composition.Circuit) (layout : Public → Composition.Layout)
    (key : Security.Setup) (seed : Security.Setup → Digest)

attribute [local irreducible] Linkage.game Last.game Lane.game

theorem sound : Machine.Sound circ layout (finish circ layout) key seed
    (selector circ layout (setup key)) := by
  intro g data m z _ _ _ root basis pin entry reach ok play
  let s := setup key g.stamp
  let a := g.stamp
  let y := initial circ layout data.statement g.pin data.batch data.alpha
  let w : WireIn := ⟨data.remaining,0⟩
  let l := Lane.first a
  change Live g data.cv (l.sequence (visitA s a) First.shape.depth le_rfl y) at reach
  unfold finish run at play
  rw [Lane.game_eq _ l,← root,← basis,← pin] at play
  change Drift.Table.play g.table (Raw.program (l.game (first s a.root) First.shape.depth
    data.cv w y)) m = _ at play
  obtain ⟨ms,x,d,v,k,folded,good,linear,count,pos,stable,more⟩ :=
    l.replay reach ok play
  have valid : y.ok := trivial
  have lin : Wire.linear y := rfl
  rw [ite_eq_right (by decide : First.shape.depth ≠ 0)] at count
  obtain ⟨b,t,m₂,o₂,f,u,h,leftOK,ok₂,lin₂,count₂,live,prior,next⟩ :=
    fromA s a x (good valid) (linear lin) count pos stable more
  obtain ⟨c,r,m₃,o₃,last,tree,j,rightOK,closed,eq⟩ :=
    fromB s a b x t ok₂ lin₂ count₂ live prior next
  let claim := (layout data.statement).claim (circ data.statement) data.batch data.alpha
  let o : Online.Transcript :=
    ⟨a,b,c,claim,(g.pin.values,ms),m₂,m₃,last,o₂,o₃,tree,x,t,r⟩
  refine ⟨o,rfl,rfl,rfl,?_,?_⟩
  · refine ⟨?_,leftOK,rightOK,closed⟩
    exact stage (s := First.shape)
      (First.view (s.first.encode) (fun _ => none))
      (First.schedule.ambiguous (s.first.encode) (fun _ => none))
      (l.localLog g.ideal) claim g.pin.points g.pin.values ms x entry folded
  · intro col found
    exact congrArg Prod.snd (eq col found)

variable {C : R1CS.ChipCircuit} (dims : Dimensions C)

def verifier := Machine.verifier (binary dims) (finish (binary dims) layout) seed
def reader := Machine.reader (binary dims) (finish (binary dims) layout) seed

def simulation (cert : Recovery.Certificate C) {q : ℕ}
    (small : q + verifierCalls < 2^128)
    (addr : Addresses) (offsets : ∀ x, addr = Composition.Layout.privateAt (layout x))
    (a : Game (Public × Proof)) (cap : a.within q) :
    Simulation dims cert (verifier layout seed dims) key q
      (backwardDecoder dims cert addr (reader layout seed dims).reader) a :=
  Machine.simulation dims cert (bounded (binary dims) layout key)
    (sound (binary dims) layout key seed) small addr offsets a cap

/-- All replay, call limits and exceptional events are internal to this proof. -/
theorem verified (cert : Recovery.Certificate C) (addr : Addresses)
    (offsets : ∀ x, addr = (layout x).privateAt) :
    Verification Ready (verifier layout seed dims)
      (backwardDecoder dims cert addr (reader layout seed dims).reader) :=
  Ironwood.Boundary.verification _
    (fun u _ => Machine.limits (binary dims) _ u seed (bounded (binary dims) layout u))
    (fun u _ _ small a cap => ⟨simulation layout u seed dims cert small addr offsets a cap⟩)

end Ironwood.Boundary.Simulator.Flow.Pipe
