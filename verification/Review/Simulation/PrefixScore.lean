import Review.Challenges.CacheDraw
import Review.Simulation.PrefixTape

/-! Reuse the outer experiment for a complete Recovery release.
EntryLogs binds both search histories to the actual stamp and entry pin. -/
noncomputable section
namespace Review.Prefix
open Drift Ironwood Boundary Composition Fields Finset Privacy.RS Privacy.Bridge
open Privacy.RS.Concrete (scatter)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 500000
attribute [local irreducible] InnerSender.send InnerSender.simulate Batching.send Batching.simulate
attribute [local irreducible] Batching.nonces released Finset.expect
open OuterProof Outer
open FiatShamir.Blake3 (Digest)
attribute [local irreducible] full afterFirst
variable (x : Security.Public) (id : Digest) (h : Online.Log) (I : Circuit) (L : Layout)
  (w : Word) (pay : Online.Log → Reference.Proof → ℝ)

def assemble (msg : InnerProof) (r : Batching.Result) (z : Outcome) : Reference.Proof :=
  let a := z.1.first
  ⟨⟨a.state,a.root⟩,⟨a.state,z.2.second.root⟩,⟨a.state,z.2.third.root⟩,msg,r.proof,z.2.stages⟩

private theorem entryScore (a : Online.Stamp) (f : Online.Log → Online.EntryPin → ℝ) :
    seen (Check.useAlgo (OuterProof.entry w a)) h f =
      𝔼 p : Pins F First.shape,
        f (h ++ [⟨⟨.first a,.entry⟩,p⟩]) (Fields.pin w p) := by
  simp only [seen,OuterProof.entry,Check.useAlgo,Algo.bind,independent,branch,
    reduceCtorEq,ite_false,Option.elim_some]
  rfl

theorem score (l : InnerCheck.History) (msg : InnerProof) (k : Batching.History)
    (r : Batching.Result) :
    outer x id h I L w pay l msg k r =
      outerScore w full x id h (fun log p => pay log (assemble msg r p)) ⟨l,k⟩
        (fun _ _ => L.claim I r.batch r.alpha) := by
  unfold outer outerWith outerScore
  apply congrArg
  funext prior tree
  let a := Reference.stamp x ⟨id,tree.digest⟩
  dsimp only
  have one : branch (.first a) ≠ none := by exact nofun
  rw [entryScore]
  unfold Fields.firstScore
  apply expect_congr rfl
  intro p _
  let e := Fields.pin w p
  change seen (Attempt.finish L I w tree a e msg r)
    (prior ++ [⟨⟨.first a,.entry⟩,p⟩] ++ liftLog (.inner a e) l ++ liftLog (.bridge a e) k) pay = _
  rw [Attempt.finish,seen_bind,seen_at _ _ _ _ one]
  simp only [seen_bind,seen_pure,EntryLogs.record,EntryLogs.calls,List.append_assoc,List.singleton_append]
  rfl

variable (s : Path) (v : Masks) (α : F) (t : Batching.Tape) (μ : F)

def Path.logs : EntryLogs := ⟨s.history,Batching.recorded (s.batch I v μ) v α t⟩

def Path.proof := assemble s.msg ⟨s.batch I v μ,t.winner,α⟩

theorem resume :
    let μ := Outer.Equation.dot (scatter v) w
    s.resume I v α t μ (outer x id h I L w pay) =
      outerScore w full x id h (fun log z => pay log (s.proof I v α t μ z))
        (s.logs I v α t μ) (fun _ _ => Fields.mixed v α w (s.claim I L)) := by
  intro μ
  unfold Path.resume
  rw [score]
  have eq : L.claim I (s.batch I v μ) α = Fields.mixed v α w (s.claim I L) :=
    Concrete.PublicTape.mixedClaim L I (Privacy.Bridge.response (s.inner.plan I) s.u s.y)
      s.ad.1 s.ad.2 v α μ
  simp only [eq]
  rfl

end Review.Prefix
