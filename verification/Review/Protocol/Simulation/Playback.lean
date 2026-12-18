import Review.Protocol.Simulation.Cache
import Review.Protocol.OuterView

/-! Reconstruct the proof and every structured query from the public
disclosure. In particular, the replay performs the sender's local tests. -/
noncomputable section
namespace Review.Protocol.Transcript
open Drift Ironwood Boundary Outer Binary Folding Fields OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

open Commitment
variable (ids : Trials) (publicInput : Security.Public) (id : Digest) (l : Online.Log)
  (tree : Tree S₁.logN) (mid : Tree S₂.logN) (endTree : Tree S₃.logN)
  (pay : Online.Log → Outcome → ℝ)

variable (k : Controls) (c : Concrete.Claim) (m : Masks) (α : F) (w : Composition.Word) (x : Three)

private theorem atExit {s : Schedule} {y : StageDraw s} {D : Type} (O : D → Type)
    (w : Composition.Word) (a : Visit s y) (u : Attempts s) (v : LinkWeights s)
    (pos : 0 < s.shape.depth) (control : a.a.r = Fields.rounds (closing y) v)
    (cnt : (a.result O w u).exit.count = s.shape.fresh 0) :
    reindex s (a.result O w u).exit cnt v =
      mix a.a (a.out O w u).exit (a.out O w u).mix := by
  obtain ⟨_,eq⟩ := weightsAtExit O a.a u a.input (disclose a.a.c a.a.t w) pos y v control
  exact eq.symm

private theorem gateEq (ok : Prop) (dec : Decidable ok) (x y : ℝ) (e : x = y) :
    (@ite ℝ ok dec x 0) = gate true ok y := by
  subst y
  unfold gate
  rw [ite_eq_left rfl]
  congr 1

theorem viewLaw :
    let o := k.sender (winners x)
    let z := points m α x
    fromTrees k m α w x ids c publicInput id l tree mid endTree pay =
      playback o c z ids publicInput id l true pay ((plan o (Honest.scalar id) c z).view w)
        tree mid endTree := by
  intro o z
  let codes := setup (Honest.scalar id)
  let p := plan o (Honest.scalar id) c z
  have firstPin : x.1.1 = (Fields.first o c z codes).c.anchors := (Fields.schedule k c m α x codes).1.1.symm
  have midPin : x.2.1.1 = (Fields.second o c z codes).c.anchors := (Fields.schedule k c m α x codes).2.1.1.symm
  have endPin : x.2.2.1 = (Fields.third o c z codes).c.anchors := (Fields.schedule k c m α x codes).2.2.1.symm
  have init : initial o c z (p.view w).1 = Fields.mixed m α w c := by
    have eq := initial_eq k m α w c x
    change initial o c z (Equation.dot (scatter (Query.Draws.weights z)) w) = _ at eq ⊢
    exact eq
  have d₁ : (p.view w).2.1 = Concrete.disclose (Fields.first o c z codes).c (Fields.first o c z codes).t w := rfl
  have d₂ : (p.view w).2.2.1 = Concrete.disclose (Fields.second o c z codes).c (Fields.second o c z codes).t w := rfl
  have d₃ : (p.view w).2.2.2.1 = Concrete.disclose (Fields.third o c z codes).c (Fields.third o c z codes).t w := rfl
  unfold playback fromTrees
  dsimp only
  rw [init,d₁,d₂,d₃]
  apply work_congr
  intro u _
  unfold fixed fixedTerminal keep
  rw [firstPin,midPin,endPin]
  apply gateEq
  apply gateEq
  refine congrArg (transition (s := S₁) (t := S₂) ids.link ids.second
    ((entry codes k c m α w x).out Routes.Closed w u).exit) ?_
  funext aux i f v
  apply gateEq
  apply gateEq
  refine congrArg (transition (s := S₂) (t := S₃) ids.link ids.third
    ((middle codes k c m α w x u).out (Outside S₁ S₂) w v).exit) ?_
  funext aux' j g r
  apply gateEq
  refine congrArg (finishWork ids.link) ?_
  funext aux'' pos
  dsimp only [p,codes] at d₁ d₂ d₃
  simp only [atExit Routes.Closed w (entry (setup (Honest.scalar id)) k c m α w x) u k.left (by decide) rfl,
    atExit (Outside S₁ S₂) w (middle (setup (Honest.scalar id)) k c m α w x u) v k.right (by decide) rfl]
  dsimp only [calls,Fields.proof,Sender.Next.message]
  simp only [d₁,d₂,d₃,List.nil_append,List.append_assoc]
  simp only [opening (Fields.first o c z (setup (Honest.scalar id))) w tree,
    opening (Fields.second o c z (setup (Honest.scalar id))) w mid,
    opening_eq (Fields.third o c z (setup (Honest.scalar id))) w endTree (by decide) (by decide) rfl,
    linkValues (Fields.first o c z (setup (Honest.scalar id))) w rfl,linkValues (Fields.second o c z (setup (Honest.scalar id))) w rfl]
  dsimp only [Visit.result,Visit.out,send,Fields.Transcript.result,last,middle,entry]
  subst o z
  rfl

end Review.Protocol.Transcript
