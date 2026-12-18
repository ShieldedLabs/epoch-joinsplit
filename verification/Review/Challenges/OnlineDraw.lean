import Review.Outer.Games
import Review.Challenges.Prefixes

/-! Integrate the structured draws locally while threading the entire
online history through the raw commitment calls. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {A B : Type}

def seen (p : Check Online.Oracle A) (h : Online.Log) (pay : Online.Log → A → ℝ) :=
  independent p.run h (fun l y => y.elim 0 (pay l))

private theorem chain (p : Algo Online.Oracle A) (f : A → Algo Online.Oracle B)
    (h : Online.Log) (pay : Online.Log → B → ℝ) :
    independent (p.bind f) h pay = independent p h fun l x => independent (f x) l pay := by
  induction p generalizing h with
  | done => rfl
  | query i g ih => simp only [Algo.bind,OuterProof.independent,ih]

theorem seen_bind (p : Check Online.Oracle A) (f : A → Check Online.Oracle B)
    (h : Online.Log) (pay : Online.Log → B → ℝ) :
    seen (p >>= f) h pay = seen p h fun l x => seen (f x) l pay := by
  unfold seen
  change independent (p.run.bind _) _ _ = _
  rw [chain]
  congr 1
  funext l y
  cases y <;> rfl

theorem seen_pure (x : A) (h : Online.Log) (pay : Online.Log → A → ℝ) :
    seen (pure x) h pay = pay h x := rfl

theorem seen_raw (p : Algo (Online.Reply .raw) A) (h : Online.Log)
    (pay : Online.Log → A → ℝ) :
    seen (Check.useAlgo (scope .raw p)) h pay = (scope .raw p).expect h pay := by
  simp only [seen,Check.useAlgo,rawThen]
  rfl

theorem seen_at (c : Online.Context) (p : Check (Online.Reply c) A)
    (h : Online.Log) (pay : Online.Log → A → ℝ) (yes : branch c ≠ none) :
    seen (atKey c p) h pay = released p fun l x => pay (h ++ liftLog c l) x :=
  structured c yes p.run h _

variable {s t : Schedule} (ids : List Link.Trial) (layout : Sender.Split s t.shape)
  (r : Sender.Stage s) (table : Sender.TableAt s) (tree : Tree s.logN)
  (nonces : List (Nonce t.shape)) (w : Composition.Word)
  (pos : Query.Sample s) (v : LinkWeights s) {x : StageDraw t}
  (p : Visit t x) (ok : Follows (t := t) layout w r pos v p)

/-- A continuation can use the successful work tapes in the analysis.
Its sender result is exactly the one computed at the chosen plan. -/
theorem fixedLink_congr
    (f g : Attempts t → Log (Online.transition s t.shape) → Sender.Next s t.shape → ℝ)
    (eq : ∀ jobs l y, p.result (Outside s t) w jobs = y.result → f jobs l y = g jobs l y) :
    fixedLink (t := t) ids layout r table tree nonces w pos v p ok f =
    fixedLink (t := t) ids layout r table tree nonces w pos v p ok g := by
  unfold fixedLink linkWork
  split
  · apply expect_congr rfl
    intro aux _
    apply SearchTape.congr
    intro i _
    apply SearchTape.congr
    intro j _
    apply work_congr
    exact fun jobs _ => eq jobs _ _ rfl
  · rfl

end Review.Fields
