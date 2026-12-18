import Review.Simulation.PrefixObserver
import Review.Sender.RecoveryComplete
import Review.Challenges.OnlineDraw

/-! Choose the local search histories before committing. Their keys
acquire the actual commitment and entry evaluations only at insertion.
The private word for the outer stages still uses the recovered seeds. -/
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
open Online OuterProof Check
open FiatShamir.Blake3 (Digest)
attribute [local irreducible] Tree.build Attempt.finish

variable {A B : Type} {Q : Type} {O : Q → Type} [∀ i, Fintype (O i)]
  (x : Security.Public) (d : Digest) (h : Online.Log)

private theorem releaseFirst (a : Algo Online.Oracle A) (s : Check O B)
    (pay : Online.Log → A → Log O → B → ℝ) :
    (a.expect h fun l t => released s (pay l t)) =
      released s fun k y => a.expect h fun l t => pay l t k y := by
  induction a generalizing h with
  | done => rfl
  | query i next ih =>
    simp only [Algo.expect]
    split
    · exact ih _ _
    · simp only [ih,InnerSender.releaseMean]

private theorem releaseEntry (w : Word) (a : Stamp) (s : Check O B)
    (pay : Online.Log → EntryPin → Log O → B → ℝ) :
    seen (useAlgo (entry w a)) h (fun l t => released s (pay l t)) =
      released s fun k y => seen (useAlgo (entry w a)) h fun l t => pay l t k y := by
  simp only [seen,OuterProof.entry,useAlgo,Algo.bind,independent,branch,reduceCtorEq,ite_false,
    Option.elim_some,InnerSender.releaseMean]

variable (I : Circuit) (L : Layout) (w : Word) (make : Attempt.InnerProgram)

section
variable (build : Algo Online.Oracle FirstTree)
  (finish : FirstTree → Stamp → EntryPin → InnerProof → Batching.Result → Check Online.Oracle B)
  (pay : Online.Log → B → ℝ)

/-- The private word is used by the commitment, the entry evaluation and
the continuation. The prefix itself supplies only public messages and logs. -/
def outerWith : Score := fun l msg k r =>
  build.expect h fun t tree =>
    let a := Reference.stamp x ⟨d,tree.digest⟩
    seen (useAlgo (entry w a)) t fun u e =>
      let history := u ++ liftLog (.inner a e) l ++ liftLog (.bridge a e) k
      seen (finish tree a e msg r) history pay

private theorem start (tree : FirstTree) (a : Stamp) :
    seen (Attempt.send L I w make finish tree a) h pay =
      released make fun l v =>
        released (Batching.send Batching.nonces (L.opening I w) v.2) fun k r =>
          seen (useAlgo (entry w a)) h fun u e =>
            seen (finish tree a e v.1 r)
              (u ++ liftLog (.inner a e) l ++ liftLog (.bridge a e) k) pay := by
  rw [Attempt.send,seen_bind]
  have hi (e : EntryPin) : branch (.inner a e) ≠ none := by exact nofun
  have hb (e : EntryPin) : branch (.bridge a e) ≠ none := by exact nofun
  simp only [seen_bind,seen_at _ _ _ _ (hi _),seen_at _ _ _ _ (hb _)]
  let f := fun u e l v k r =>
    seen (finish tree a e (v : InnerProof × Plan).1 r)
      (u ++ liftLog (.inner a e) l ++ liftLog (.bridge a e) k) pay
  let run := fun v : InnerProof × Plan => Batching.send Batching.nonces (L.opening I w) v.2
  refine (releaseEntry h w a make (fun u e l v => released (run v) (f u e l v))).trans ?_
  apply InnerSender.releaseEq
  intro l v
  exact releaseEntry h w a (run v) (fun u e => f u e l v)

/-- Move the two local searches ahead of any first commitment that
uses only the compression branch. Retain the actual stamp on insertion. -/
theorem rearrangeWith (raw : Algo (Online.Reply .raw) FirstTree) :
    seen (do
      let tree ← useAlgo (scope .raw raw)
      Attempt.send L I w make finish tree (Reference.stamp x ⟨d,tree.digest⟩)) h pay =
      released make fun l v =>
        released (Batching.send Batching.nonces (L.opening I w) v.2)
          (outerWith x d h w (scope .raw raw) finish pay l v.1) := by
  simp only [seen_bind,seen_raw,start]
  rw [releaseFirst]
  apply InnerSender.releaseEq
  intro l v
  rw [releaseFirst]
  rfl

end

variable (pay : Online.Log → Reference.Proof → ℝ)

def outer := outerWith x d h w (firstTree w) (Attempt.finish L I w) pay

theorem rearrange :
    seen (Attempt.prove L I w make x d) h pay =
      released make fun l v =>
        released (Batching.send Batching.nonces (L.opening I w) v.2)
          (outer x d h I L w pay l v.1) := by
  exact rearrangeWith x d h I L w make (Attempt.finish L I w) pay _

variable {C : R1CS.ChipCircuit} (p : Placement.Checked) (wit : R1CS.Witness C.numWords)
  (m : Masks) (kernel : Certified C)
  (sat : p.Satisfies C.toInstance kernel.certificate.publicSize x wit)

include sat in
theorem prepare :
    let J := binary kernel.dimensions x
    (𝔼 r, seen (Review.prove kernel.dimensions p x wit r m d) h pay) =
      coupled J m (p.rsBits wit) (fun r => outer x d h J p.layout (p.rsWord wit r + scatter m) pay) := by
  intro J
  refine Eq.trans ?_ (exchange p m kernel x wit sat
    (fun r => outer x d h J p.layout (p.rsWord wit r + scatter m) pay))
  apply expect_congr rfl
  intro r _
  exact rearrange x d h J p.layout (p.rsWord wit r + scatter m)
    (InnerSender.send J (p.rsBits wit) r.1) pay

end Review.Prefix
