import Review.FirstDraw

/-! In each link, draw positions, mixing weights and the next stage's
field tape before searching for any nonces. The participant still sees
the same history on release, including the auxiliary sampling tapes. -/
noncomputable section
namespace Review.Fields
open DriftLab Ironwood Boundary Outer Binary Folding
open Privacy.RS Privacy.RS.Concrete Finset
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

private theorem guard {Q : Type} {O : Q → Type} [∀ q, Fintype (O q)]
    (p : Prop) [Decidable p] (pay : Log O → Unit → ℝ) :
    released (Check.require p) pay = if p then pay [] () else 0 := by
  by_cases ok : p <;> simp [released,Check.require,logged,ok]

variable (ids : List Link.Trial)

theorem terminalDraws (u : Sender.TableAt S₃) (tree : OuterProof.Tree S₃.logN)
    (r : Sender.Stage S₃) (pay : Log Sender.EndOracle → Sender.Last → ℝ) :
    released (Sender.terminal u tree r ids) pay =
    if Terminal.regular r.exit ∧ Commitment.Projection.coefficient r.exit.path ≠ 0 then
      𝔼 pos, 𝔼 aux, SearchTape.draw ids (fun j : Sampling S₃ =>
        pay (finalLog r.exit j aux pos r.column)
          (((Terminal.split r.column).2,j.winner),
            OuterProof.reveal (OuterProof.encoded S₃ u) tree pos)) (fun _ => 0)
    else 0 := by
  rw [Sender.terminal,released_bind,guard]
  split
  · simp only [released_bind,released_pure,List.nil_append,List.append_nil]
    erw [SearchTape.success (m := 2^queryBits) (A := Query.Sample S₃ × Link.Tape)]
    rw [← univ_product_univ,expect_product]
    rfl
  · rfl

variable {s t : Schedule} [Nonempty (Query.Sample s)] (layout : Sender.Split s t.shape)
  (r : Sender.Stage s)

abbrev Mix (s : Schedule) (r : Sender.Stage s) := Link.Index r.exit s.queries → F

def carried (pos : Query.Sample s) (v : Mix s r) :=
  Boundary.carry (s := s) (b := t.shape) (fun u i => encode u i.val) layout.symm
    r.exit pos (Sender.values s r pos) v

private theorem order {P V X Z A : Type} [Fintype P] [Fintype V] [Fintype X]
    [Fintype Z] [Fintype A] (f : P → V → X × Z → A → ℝ) :
    (𝔼 p, 𝔼 v, 𝔼 x, 𝔼 a, f p v x a) =
    𝔼 x, 𝔼 y : P × A, 𝔼 v, 𝔼 z, f y.1 v (x,z) y.2 := by
  conv_rhs =>
    arg 2; ext x
    rw [← univ_product_univ,expect_product]
  conv_rhs => rw [expect_comm]
  apply expect_congr rfl
  intro p _
  conv_rhs =>
    arg 2; ext x
    rw [expect_comm]
  conv_rhs => rw [expect_comm]
  apply expect_congr rfl
  intro v _
  conv_lhs => rw [← univ_product_univ,expect_product]
  apply expect_congr rfl
  intro x _
  rw [expect_comm]

theorem nextDraws (u : Sender.TableAt s) (tree : OuterProof.Tree s.logN)
    (nonces : List (Nonce t.shape)) (w : Composition.Word)
    (plan : Query.Sample s → Mix s r → StageDraw t → Stage t)
    (fit : ∀ pos v x, Matches x (plan pos v x))
    (ready : ∀ pos v x, Ready (plan pos v x) (carried (t := t) layout r pos v))
    (same : ∀ pos v x, (plan pos v x).t w = layout r.column)
    (pay : Log (Online.transition s t.shape) → Sender.Next s t.shape → ℝ) :
    released (Sender.next (s := s) (b := t.shape) layout u tree r ids nonces) pay =
    if Commitment.Projection.coefficient r.exit.path ≠ 0 then
      𝔼 pos, 𝔼 v, 𝔼 x : StageDraw t, 𝔼 aux,
      SearchTape.draw ids (fun i : Sampling s =>
      SearchTape.draw ids (fun j : SearchTape Link.Trial (2^13) (Mix s r) =>
      work (s := t) nonces t.shape.depth fun jobs =>
        let a := plan pos v x
        let d := disclose a.c a.t w
        let y := render (Outside s t) a (carried (t := t) layout r pos v) d jobs
        let old := OuterProof.reveal (OuterProof.encoded s u) tree pos
        pay (history y i aux (r.exit,⟨x.1,d.2.1⟩) pos v j)
          ⟨d.2.1,i.winner,j.winner,⟨old,Sender.values s r pos⟩,y.result a w⟩)
        (fun _ => 0)) (fun _ => 0)
    else 0 := by
  rw [Sender.next,released_bind,guard]
  split
  case isFalse => rfl
  rw [released_bind,released_ask]
  simp only [released_bind,released_pure,List.nil_append,List.append_nil,
    Sender.positions,Sender.weights]
  rw [order]
  apply expect_congr rfl
  intro pins _
  erw [SearchTape.success (m := 2^queryBits) (A := Query.Sample s × Link.Tape)]
  apply expect_congr rfl
  rintro ⟨pos,aux⟩ _
  simp only [← SearchTape.average]
  apply SearchTape.congr
  intro i _
  erw [SearchTape.success (m := 2^13) (A := Mix s r)]
  conv_rhs => rw [SearchTape.average]
  apply expect_congr rfl
  intro v _
  apply SearchTape.congr
  intro j _
  let a := fun z : Rolls t t.shape.depth => plan pos v (pins,z)
  erw [stage (s := t) nonces (Outside s t) w (layout r.column) (carried (t := t) layout r pos v)
    pins a (fun z => (fit pos v (pins,z)).2) (fun z => ready pos v (pins,z))
    (fun z => (fit pos v (pins,z)).1) (fun z => same pos v (pins,z))]
  apply expect_congr rfl
  intro z _
  have value : (disclose (a z).c (a z).t w).2.1 = fun j => eval (pins j) (layout r.column) := by
    change (fun j => eval ((a z).c.anchors j) ((a z).t w)) = _
    rw [show (a z).c.anchors = pins from (fit pos v (pins,z)).1,same pos v (pins,z)]
  dsimp only [a] at value
  erw [value]
  rfl

end Review.Fields
