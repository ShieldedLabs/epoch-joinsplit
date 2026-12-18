import Review.Protocol.Simulation.Visits
import Review.Challenges.MoveDraw

/-! Moving a later field draw across a link preserves the whole query log,
including the sender's local refusal tests. -/
noncomputable section
namespace Review.Protocol.Transcript
open Drift Ironwood Boundary Outer Binary Folding Fields OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1600000

variable {Z : Type} [Fintype Z] [Nonempty Z] {s t : Schedule}

theorem acceptedEq (width : ℕ) {x : StageDraw t} (p q : Visit t x)
    (n : ℕ) (fit : n ≤ t.shape.depth) (old : List F) :
    accepted width p.a n fit old = accepted width q.a n fit old := by
  induction n generalizing old with
  | zero => rfl
  | succ n ih =>
    let i : Fin t.shape.depth := ⟨n,fit⟩
    have h := congrFun (p.fit.2.trans q.fit.2.symm) i
    have e : p.a.c.fresh i = q.a.c.fresh i := congrArg Prod.fst h
    have r : p.a.c.r i = q.a.c.r i := congrArg (fun v => v.2.1) h
    rw [accepted,accepted]
    dsimp only
    erw [e,r,ih]

variable (ids : List Link.Trial) (code : RS.Code s F) (width : ℕ) (layout : Sender.Split s t.shape)
  (r : Sender.Stage s) (table : Sender.TableAt s) (tree : Tree s.logN)
  (nonces : List (Nonce t.shape)) (w : Composition.Word)
  (pos : Query.Sample s) (v : LinkWeights s) {x : StageDraw t}
  (p : Visit t x) (ok : Follows (t := t) code layout w r pos v p)

theorem link_average
    (pay : Attempts t → Log (Online.transition s t.shape) → Sender.Next s t.shape → Z → ℝ) :
    fixed (t := t) ids code width layout r table tree nonces w pos v p ok
      (fun jobs l y => 𝔼 z, pay jobs l y z) =
    𝔼 z, fixed (t := t) ids code width layout r table tree nonces w pos v p ok
      (fun jobs l y => pay jobs l y z) := by
  unfold fixed transition
  split
  · by_cases good : accepted width p.a t.shape.depth le_rfl (outgoing r.exit)
    · simp only [good,ite_true,work_average,SearchTape.average]
      rw [expect_comm]
    · simp only [good,ite_false]
      simp only [Fintype.expect_const]
  · simp

theorem changeLink (r' : Sender.Stage s) (table' : Sender.TableAt s)
    (q : Visit t x) (next : Follows (t := t) code layout w r' pos v q)
    (f g : Attempts t → Log (Online.transition s t.shape) → Sender.Next s t.shape → ℝ)
    (same : r = r') (source : table = table')
    (eq : ∀ jobs l y, p.result (Outside s t) w jobs = q.result (Outside s t) w jobs →
      f jobs l y = g jobs l y) :
    fixed (t := t) ids code width layout r table tree nonces w pos v p ok f =
    fixed (t := t) ids code width layout r' table' tree nonces w pos v q next g := by
  subst r' table'
  have anchors : (Concrete.disclose p.a.c p.a.t w).2.1 = (Concrete.disclose q.a.c q.a.t w).2.1 := by
    change (fun j => eval (p.a.c.anchors j) (p.a.t w)) = fun j => eval (q.a.c.anchors j) (q.a.t w)
    rw [p.fit.1,q.fit.1,ok.table,next.table]
  unfold fixed transition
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
    rw [acceptedEq width p q]
    split
    · erw [anchors,log,result]
      exact eq jobs _ _ result
    · rfl
  · rfl

theorem fixedCongr
    (f g : Attempts t → Log (Online.transition s t.shape) → Sender.Next s t.shape → ℝ)
    (eq : ∀ jobs l y, p.result (Outside s t) w jobs = y.result → f jobs l y = g jobs l y) :
    fixed (t := t) ids code width layout r table tree nonces w pos v p ok f =
    fixed (t := t) ids code width layout r table tree nonces w pos v p ok g := by
  unfold fixed transition
  split
  · apply expect_congr rfl
    intro aux _
    apply SearchTape.congr
    intro i _
    apply SearchTape.congr
    intro j _
    apply work_congr
    intro jobs _
    split
    · exact eq jobs _ _ rfl
    · rfl
  · rfl

end Review.Protocol.Transcript
