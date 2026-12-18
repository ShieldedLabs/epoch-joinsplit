import Review.Protocol.Simulation.Playback
import Review.Protocol.Simulation.FieldTape

/-! Attach the public prefix to the reconstructed outer proof. The entry
pin and the three commitment roots come from the actual disclosure. -/
noncomputable section
namespace Review.Protocol.Recovery
open Drift Ironwood Boundary Composition Fields Finset Privacy.RS
open Privacy.RS.Concrete (scatter)
open FiatShamir.Blake3 (Digest)
open OuterProof (full average)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 380000
attribute [local irreducible] Finset.expect full Batching.nonces released SearchTape.draw

open Outer Commitment
abbrev Follow := Digest → Option Message → Algo Online.Oracle Bool

variable (x : Security.Public) (d : Digest) (h : Online.Log) (I : Circuit) (L : Layout)
  (w : Word) (s : Prefix.Path) (t : Batching.Tape) (after : Follow)
  (v : Masks) (α μ : F)

def message (out : Outcome) : Message :=
  let z := s.proof I v α t μ out
  (z.first,⟨z.second,z.third,z.inner,z.bridge,z.stages⟩)

def report (log : Online.Log) (out : Outcome) :=
  Prefix.yes log (after d (some (message I s t v α μ out)))

def pathScore :=
  let μ := Equation.dot (scatter v) w
  s.resume I v α t μ (continuation x d h I L (after d) w)

attribute [local irreducible] Honest.firstTree Honest.later Protocol.rounds

theorem prefixScore :
    let μ := Equation.dot (scatter v) w
    pathScore x d h I L w s t after v α =
      Transcript.startScore v α w full (s.claim I L) x d h
        (report d I s t after v α μ) (s.logs I v α t μ) := by
  intro μ
  have eq : L.claim I (s.batch I v μ) α = Fields.mixed v α w (s.claim I L) :=
    Concrete.PublicTape.mixedClaim L I (Privacy.Bridge.response (s.inner.plan I) s.u s.y)
      s.ad.1 s.ad.2 v α μ
  unfold pathScore Prefix.Path.resume continuation Prefix.outerWith Transcript.startScore
  apply congrArg (Algo.expect (Honest.firstTree w d) h)
  funext prior tree
  dsimp only
  rw [Prefix.entryScore]
  apply expect_congr rfl
  intro p _
  rw [finish,seen_bind]
  by_cases ok : suffix 9 p
  · have yes : suffix 9 (Fields.pin w p).points := ok
    have pass : Check.require (O := Online.Oracle) (suffix 9 (Fields.pin w p).points) = pure () := by
      simp [Check.require,yes]; rfl
    erw [pass,seen_pure]
    simp only [ite_true,seen_pure,seen_bind,
      seen_at (.first (Reference.stamp x ⟨d,tree.digest⟩)) _ _ _ (by simp [OuterProof.branch]),Transcript.keep,ok,
      EntryLogs.record,EntryLogs.calls,List.append_assoc,List.singleton_append]
    erw [eq]
    rfl
  · have no : ¬suffix 9 (Fields.pin w p).points := ok
    rw [InnerSender.releaseZero _ (by intro l r; exact ite_eq_right ok)]
    simp only [Check.require,no,ite_false]
    rfl

end Review.Protocol.Recovery
