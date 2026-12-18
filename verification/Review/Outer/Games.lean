import Review.Outer.Once

/-! Both experiments use the same prover, oracle log and public trial
identifier. The only change is how structured queries are answered. -/
noncomputable section
namespace Review.OuterProof
open Drift Ironwood Boundary Online
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option maxRecDepth 6000
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 500000

variable {A B : Type}

/-- An independent draw can be made before any oracle computation. -/
theorem commute {Q Z : Type} [Fintype Z] {O : Q → Type} [DecidableEq Q]
    [∀ k, Fintype (O k)] [∀ k, Nonempty (O k)] (p : Algo O A) (h : Log O)
    (pay : Z → Log O → A → ℝ) :
    (𝔼 d, p.expect h (pay d)) = p.expect h fun l t => 𝔼 d, pay d l t := by
  induction p generalizing h with
  | done => rfl
  | query k f ih =>
    simp only [Algo.expect]
    cases h.lookup k with
    | some y => exact ih y _
    | none =>
      dsimp only
      rw [Finset.expect_comm]
      exact Finset.expect_congr rfl fun y _ => ih y _

theorem rawThen (p : Algo (Online.Reply .raw) A) (f : A → Algo Online.Oracle B)
    (h : Online.Log) (pay : Online.Log → B → ℝ) :
    independent ((scope .raw p).bind f) h pay =
      (scope .raw p).expect h fun l t => independent (f t) l pay := by
  induction p generalizing h with
  | done => rfl
  | query k g ih =>
    simp only [scope,Algo.bind,independent,branch,ite_true,Algo.expect,ih]
    cases h.lookup ⟨.raw,k⟩ <;> rfl

variable (w : Composition.Word) (claim : Stamp → EntryPin → Boundary.Claim)
    (x : Security.Public) (h : Online.Log)

private theorem runProver (ids : Trials) (d : Digest) :
    (prove ids w claim x d).run = (firstTree w).bind (fun t =>
      (send ids w claim t (Reference.stamp x ⟨d,t.digest⟩)).run) := by
  simp only [prove,Check.useAlgo,Check.bind,bind,Algo.bind_assoc,Algo.bind]

/-- One change of experiment covers the entire standalone outer prover,
including work search and refusal. Count only calls before the attempt.
The observer sees the final log and can rerun the public verifier. -/
theorem challengesBound (pay : Digest → Online.Log → Option (Statement × Proof) → ℝ)
    (bounded : ∀ d l y, pay d l y ∈ Set.Icc 0 1) :
    |(𝔼 d, (prove full w claim x d).run.expect h (pay d)) -
      (𝔼 d, independent (prove full w claim x d).run h (pay d))| ≤ (h.length : ℝ) / 2^256 := by
  have bound := trialBound x w h (fun t a => (send full w claim t a).run)
    (fun _ a => pay a.state) (fun _ a => bounded a.state)
    (fun t a l fresh => senderDraws full fullDistinct w claim t a l fresh _)
  simp only [runProver,Algo.expect_bind,firstTree,commit,rawThen]
  rw [commute,commute]
  exact bound

end Review.OuterProof
