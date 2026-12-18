import Review.Protocol.Folds
import Review.Challenges.FoldDraw

/-! Read every scalar test from the local oracle history. Failed close
queries stay in the history, but only winning answers advance the fold. -/
noncomputable section
namespace Review.Protocol
open Drift Ironwood Boundary Outer Binary Folding Fields Finset
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 600000

variable {s : Shape} {D : Type} (O : D → Type) (width : ℕ)

def allowed : List F → Log (Outer.Answer F s O) → Prop
  | _, [] => True
  | old, ⟨.probes .., p⟩ :: l => suffix width p ∧ allowed old l
  | old, ⟨.close _ _ _ p _ _, y⟩ :: l =>
      if y.1 = 0 then
        (y.2.1 ≠ 0 ∧ y.2.1 ≠ 1 ∧ y.2.1 ∉ old) ∧ allowed (heads p) l
      else allowed old l
  | old, _ :: l => allowed old l

variable {n : ℕ} (x : State F s (n+1)) (a : Packet F s)
  (p : Points F s n) (e : Folding.Reply F s n)
  (t : SearchTape (Nonce s) (2^s.workBits) (F × Weights F n (s.fresh n)))
  (y : F × Weights F n (s.fresh n)) (old : List F) (l : Log (Outer.Answer F s O))

theorem allowedClose (fail : ∀ z ∈ t.failed, z.2.1 ≠ 0) :
    allowed O width old (t.log (O := Outer.Answer F s O)
      (Sender.closeKey x a p e) (fun _ => Equiv.refl (Coins Inner.GF128 s n)) y ++ l) ↔
      (y.1 ≠ 0 ∧ y.1 ≠ 1 ∧ y.1 ∉ old) ∧ allowed O width (heads p) l := by
  obtain ⟨failed,i⟩ := t
  dsimp only at fail ⊢
  induction failed with
  | nil =>
    simp only [SearchTape.log,List.nil_append,List.map_singleton,List.singleton_append,
      Sender.closeKey,allowed]
    split
    · rfl
    · rename_i h
      exact (h rfl).elim
  | cons z f ih =>
    simp only [SearchTape.log,List.cons_append,List.map_cons,Sender.closeKey,allowed]
    split
    · rename_i h
      exact (fail z List.mem_cons_self h).elim
    exact ih (fun v hv => fail v (List.mem_cons_of_mem _ hv))

variable [∀ i, Fintype (O i)]

private theorem zero {Q A : Type} {R : Q → Type} [∀ i, Fintype (R i)] (b : Check R A) :
    released b (fun _ _ => 0) = 0 := by
  unfold released
  have h : ∀ g : Algo R (Option A), logged g (fun _ _ => 0) = 0 := by
    intro g
    induction g with
    | done => rfl
    | query i f ih => simp [logged,ih]
  refine Eq.trans ?_ (h b.run)
  congr 1
  funext r v
  cases v <;> rfl

theorem releaseGuard {Q : Type} {R : Q → Type} [∀ i, Fintype (R i)]
    (ok : Prop) [Decidable ok] (pay : Log R → Unit → ℝ) :
    released (Check.require ok) pay = if ok then pay [] () else 0 := by
  by_cases ok : ok <;> simp [released,Check.require,logged,ok]

local instance {n k : ℕ} : Nonempty (Weights F n k) := by
  cases n <;> simp only [Weights] <;> infer_instance

/-- The guard can be evaluated after replay, even for payoffs that
depend on the entire history. -/
theorem filterRounds (ids : List (Nonce s)) (n : ℕ) (state : State F s n)
    (table : Table F s.m n) (pending : List F)
    (pay : Log (Outer.Answer F s O) → Sender.Result s n → ℝ) :
    released (rounds O width ids n state table pending) pay =
    released (Sender.rounds O ids n state table) fun log out =>
      if allowed O width pending log then pay log out else 0 := by
  induction n generalizing pending with
  | zero => simp [rounds,Sender.rounds,released_pure,allowed]
  | succ n ih =>
    rw [rounds,Sender.rounds,released_bind,released_bind,released_ask,released_ask]
    apply expect_congr rfl
    intro points _
    simp only [released_bind,releaseGuard,List.nil_append,List.singleton_append,allowed]
    by_cases valid : suffix width points
    swap
    · simp only [valid,false_and,ite_false]
      simp only [zero]
    simp only [valid,ite_true,true_and,Sender.work]
    erw [SearchTape.success (m := 2^s.workBits) (A := F × Weights F n (s.fresh n)),
      SearchTape.success (m := 2^s.workBits) (A := F × Weights F n (s.fresh n))]
    apply expect_congr rfl
    intro y _
    apply SearchTape.congr
    intro t hit
    have close (r) := allowedClose O width state (Wire.header state table).packet points
      (answer points table) t y pending r hit.2
    simp only [released_pure,List.append_nil,close]
    split
    · rename_i ok
      simp only [and_iff_right ok,ih]
    · rename_i no
      simp only [no,false_and,ite_false,zero]

open Privacy.RS.Concrete

variable {u : Schedule} (stage : Fields.Stage u)

/-- For a fixed stage the guard depends only on the challenge tape. -/
def accepted : (k : ℕ) → k ≤ u.shape.depth → List F → Prop
  | 0, _, _ => True
  | k+1, fit, pending =>
    let i : Fin u.shape.depth := ⟨k,fit⟩
    let p := stage.c.fresh i
    let r := stage.c.r i
    suffix width p ∧ (r ≠ 0 ∧ r ≠ 1 ∧ r ∉ pending) ∧ accepted k i.isLt.le (heads p)

omit [∀ i, Fintype (O i)] in
theorem allowedPlay (d : Disclosure u) (jobs : Attempts u) {ids : List (Nonce u.shape)}
    (valid : ∀ i, (jobs i).Valid ids) (k : ℕ) (fit : k ≤ u.shape.depth)
    (state : State F u.shape k) (v : Fin state.count → F) (pending : List F) :
    allowed O width pending (play O stage d jobs k fit state v).log ↔
      accepted width stage k fit pending := by
  induction k generalizing pending with
  | zero => simp [play,allowed,accepted]
  | succ k ih =>
    let i : Fin u.shape.depth := ⟨k,fit⟩
    rw [play,accepted]
    dsimp only
    rw [allowed]
    erw [allowedClose O width _ _ _ _ (jobs i) _ pending _ (valid i).2,ih]

/-- Sample the folds first, then all remaining work. Only accepted
draws contribute, with the exact original probability of each log. -/
theorem stageDraws (ids : List (Nonce u.shape)) (w : Composition.Word)
    (table : Sender.TableAt u) (input : Binary.Sum F u.shape.m u.shape.depth)
    (pins : Pins F u.shape) (plan : Rolls u u.shape.depth → Fields.Stage u)
    (rolls : ∀ z, (plan z).roll = z) (ready : ∀ z, Ready (plan z) input)
    (anchors : ∀ z, (plan z).c.anchors = pins) (same : ∀ z, (plan z).t w = table)
    (pending : List F) (pay : Log (Outer.Answer F u.shape O) → Sender.Stage u → ℝ) :
    released (rounds O width ids u.shape.depth
      (start input pins (fun j => eval (pins j) table)) table pending) pay =
    𝔼 z, work ids u.shape.depth fun jobs =>
      let a := plan z
      let out := render O a input (disclose a.c a.t w) jobs
      if accepted width a u.shape.depth le_rfl pending then pay out.log (out.result a w) else 0 := by
  rw [filterRounds,Fields.stage ids O w table input pins plan rolls ready anchors same]
  apply expect_congr rfl
  intro z _
  apply work_congr
  intro jobs valid
  dsimp only [render]
  exact if_congr (allowedPlay O width (plan z) _ jobs valid _ _ _ _ pending) rfl rfl

end Review.Protocol
