import Review.Challenges.OnlineDraw

/-! The draws for later stages can be made before the work searches.
A refusal still contributes zero. Completing the plan early preserves
the entire visible history, including unsuccessful work attempts. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

variable {Z : Type} [Fintype Z] {s t : Schedule}

theorem work_average (ids : List (Nonce s.shape)) (n : ℕ)
    (pay : Jobs s n → Z → ℝ) :
    work ids n (fun u => 𝔼 z, pay u z) = 𝔼 z, work ids n (fun u => pay u z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [work,ih,SearchTape.average]

variable (ids : List Link.Trial) (layout : Sender.Split s t.shape)
  (r : Sender.Stage s) (table : Sender.TableAt s) (tree : Tree s.logN)
  (nonces : List (Nonce t.shape)) (w : Composition.Word)
  (pos : Query.Sample s) (v : LinkWeights s) {x : StageDraw t}
  (p : Visit t x) (ok : Follows (t := t) layout w r pos v p)

theorem link_average
    (pay : Attempts t → Log (Online.transition s t.shape) → Sender.Next s t.shape → Z → ℝ) :
    fixedLink (t := t) ids layout r table tree nonces w pos v p ok
      (fun jobs l y => 𝔼 z, pay jobs l y z) =
    𝔼 z, fixedLink (t := t) ids layout r table tree nonces w pos v p ok
      (fun jobs l y => pay jobs l y z) := by
  unfold fixedLink linkWork
  split
  · simp only [work_average,SearchTape.average]
    rw [expect_comm]
  · simp

theorem changeLink (r' : Sender.Stage s) (table' : Sender.TableAt s)
    (q : Visit t x) (next : Follows (t := t) layout w r' pos v q)
    (f g : Attempts t → Log (Online.transition s t.shape) → Sender.Next s t.shape → ℝ)
    (same : r = r') (source : table = table')
    (eq : ∀ jobs l y, p.result (Outside s t) w jobs = q.result (Outside s t) w jobs →
      f jobs l y = g jobs l y) :
    fixedLink (t := t) ids layout r table tree nonces w pos v p ok f =
    fixedLink (t := t) ids layout r' table' tree nonces w pos v q next g := by
  subst r' table'
  have anchors : (disclose p.a.c p.a.t w).2.1 = (disclose q.a.c q.a.t w).2.1 := by
    change (fun j => eval (p.a.c.anchors j) (p.a.t w)) = fun j => eval (q.a.c.anchors j) (q.a.t w)
    rw [p.fit.1,q.fit.1,ok.table,next.table]
  unfold fixedLink linkWork
  split
  · apply expect_congr rfl
    intro aux _
    apply SearchTape.congr
    intro i _
    apply SearchTape.congr
    intro j _
    apply work_congr
    intro jobs _
    obtain ⟨log,result⟩ := ok.agree next jobs
    dsimp only [history]
    erw [anchors,log,result]
    exact eq jobs _ _ result
  · rfl

end Review.Fields
