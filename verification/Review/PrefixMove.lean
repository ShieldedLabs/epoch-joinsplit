import Review.PrefixObserver
import Review.RecoveryComplete
import Review.OnlineDraw

/-! Choose the local search histories before committing. Their keys
acquire the actual commitment and entry evaluations only at insertion.
The private word for the outer stages still uses the recovered seeds. -/
noncomputable section
namespace Review.Prefix
open DriftLab Ironwood Boundary Composition Fields Finset Privacy.RS Privacy.Bridge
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
  (pay : Online.Log → Reference.Proof → ℝ)

def outer : Score := fun l msg k r =>
  (firstTree w).expect h fun t tree =>
    let a := Reference.stamp x ⟨d,tree.digest⟩
    seen (useAlgo (entry w a)) t fun u e =>
      let history := u ++ liftLog (.inner a e) l ++ liftLog (.bridge a e) k
      seen (Attempt.finish L I w tree a e msg r) history pay

private theorem start (tree : FirstTree) (a : Stamp) :
    seen (Attempt.send L I w make tree a) h pay =
      released make fun l v =>
        released (Batching.send Batching.nonces (L.opening I w) v.2) fun k r =>
          seen (useAlgo (entry w a)) h fun u e =>
            seen (Attempt.finish L I w tree a e v.1 r)
              (u ++ liftLog (.inner a e) l ++ liftLog (.bridge a e) k) pay := by
  rw [Attempt.send,seen_bind]
  have hi (e : EntryPin) : branch (.inner a e) ≠ none := by exact nofun
  have hb (e : EntryPin) : branch (.bridge a e) ≠ none := by exact nofun
  simp only [seen_bind,seen_at _ _ _ _ (hi _),seen_at _ _ _ _ (hb _)]
  let f := fun u e l v k r =>
    seen (Attempt.finish L I w tree a e (v : InnerProof × Plan).1 r)
      (u ++ liftLog (.inner a e) l ++ liftLog (.bridge a e) k) pay
  let run := fun v : InnerProof × Plan => Batching.send Batching.nonces (L.opening I w) v.2
  refine (releaseEntry h w a make (fun u e l v => released (run v) (f u e l v))).trans ?_
  apply InnerSender.releaseEq
  intro l v
  exact releaseEntry h w a (run v) (fun u e => f u e l v)

theorem rearrange :
    seen (Attempt.prove L I w make x d) h pay =
      released make fun l v =>
        released (Batching.send Batching.nonces (L.opening I w) v.2)
          (outer x d h I L w pay l v.1) := by
  rw [Attempt.prove,seen_bind]
  simp only [firstTree,commit,seen_raw,start]
  rw [releaseFirst]
  apply InnerSender.releaseEq
  intro l v
  rw [releaseFirst]
  rfl

variable {C : R1CS.ChipCircuit} (p : Placement.Checked) (wit : R1CS.Witness C.numWords)
  (m : Masks) (kernel : Certified C) (covers : Placement.covers p.data C)
  (sat : C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor kernel.certificate.publicSize x) wit)

include covers sat in
theorem prepare :
    let J := binary kernel.dimensions x
    (𝔼 r, seen (Review.prove kernel.dimensions p x wit r m d) h pay) =
      coupled J m (p.rsBits wit) (fun r => outer x d h J p.layout (p.rsWord wit r + scatter m) pay) := by
  intro J
  refine Eq.trans ?_ (exchange p m kernel x wit covers sat
    (fun r => outer x d h J p.layout (p.rsWord wit r + scatter m) pay))
  apply expect_congr rfl
  intro r _
  exact rearrange x d h J p.layout (p.rsWord wit r + scatter m)
    (InnerSender.send J (p.rsBits wit) r.1) pay

end Review.Prefix
