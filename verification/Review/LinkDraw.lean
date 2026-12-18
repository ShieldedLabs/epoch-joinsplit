import Review.Visit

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

def endWork (x : State F S₃.shape 0) (use : Link.Tape → Sampling S₃ → ℝ) :=
  if Terminal.regular x ∧ Commitment.Projection.coefficient x.path ≠ 0 then
    𝔼 aux, SearchTape.draw ids (use aux) (fun _ => 0)
  else 0

def fixedTerminal (u : Sender.TableAt S₃) (tree : OuterProof.Tree S₃.logN)
    (r : Sender.Stage S₃) (pos : Query.Sample S₃)
    (pay : Log Sender.EndOracle → Sender.Last → ℝ) :=
  endWork ids r.exit fun aux j =>
    pay (finalLog r.exit j aux pos r.column)
      (((Terminal.split r.column).2,j.winner),OuterProof.reveal (OuterProof.encoded S₃ u) tree pos)

theorem terminalDraws (u : Sender.TableAt S₃) (tree : OuterProof.Tree S₃.logN)
    (r : Sender.Stage S₃) (pay : Log Sender.EndOracle → Sender.Last → ℝ) :
    released (Sender.terminal u tree r ids) pay =
      𝔼 pos, fixedTerminal ids u tree r pos pay := by
  unfold fixedTerminal endWork
  rw [Sender.terminal,released_bind,guard]
  split
  · simp only [released_bind,released_pure,List.nil_append,List.append_nil]
    erw [SearchTape.success (m := 2^queryBits) (A := Query.Sample S₃ × Link.Tape)]
    rw [← univ_product_univ,expect_product]
    rfl
  · simp

variable {s t : Schedule} [Nonempty (Query.Sample s)] (layout : Sender.Split s t.shape)
  (r : Sender.Stage s)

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

variable (u : Sender.TableAt s) (tree : OuterProof.Tree s.logN)
    (nonces : List (Nonce t.shape)) (w : Composition.Word)
    (plan : Query.Sample s → LinkWeights s → (x : StageDraw t) → Visit t x)
    (follows : ∀ pos v x, Follows (t := t) layout w r pos v (plan pos v x))
    (pay : Log (Online.transition s t.shape) → Sender.Next s t.shape → ℝ)

abbrev MixTape (s : Schedule) (x : State F s.shape 0) :=
  SearchTape Link.Trial (2^13) (Link.Index x s.queries → F)

def linkWork (x : State F s.shape 0)
    (use : Link.Tape → Sampling s → MixTape s x → Attempts t → ℝ) :=
  if Commitment.Projection.coefficient x.path ≠ 0 then
    𝔼 aux, SearchTape.draw ids (fun i => SearchTape.draw ids (fun j =>
      work (s := t) nonces t.shape.depth (use aux i j)) (fun _ => 0)) (fun _ => 0)
  else 0

/-- The remaining work and auxiliary randomness after fixing the public
draws at this link. The exit state still fixes the type of failed replies. -/
def fixedLink (pos : Query.Sample s) (v : LinkWeights s) {x : StageDraw t}
    (p : Visit t x) (ok : Follows (t := t) layout w r pos v p)
    (observe : Attempts t → Log (Online.transition s t.shape) → Sender.Next s t.shape → ℝ) :=
  linkWork (s := s) (t := t) ids nonces r.exit fun aux i j jobs =>
    let d := disclose p.a.c p.a.t w
    let weights := reindex s r.exit ok.input.choose v
    let old := OuterProof.reveal (OuterProof.encoded s u) tree pos
    observe jobs (history (p.out (Outside s t) w jobs) i aux (r.exit,⟨x.1,d.2.1⟩) pos weights j)
      ⟨d.2.1,i.winner,j.winner,⟨old,Sender.values s r pos⟩,p.result (Outside s t) w jobs⟩

theorem nextDraws [Nonempty (StageDraw t)] :
    released (Sender.next (s := s) (b := t.shape) layout u tree r ids nonces) pay =
      𝔼 pos, 𝔼 v, 𝔼 x, fixedLink (t := t) ids layout r u tree nonces w pos v
        (plan pos v x) (follows pos v x) (fun _ => pay) := by
  unfold fixedLink linkWork
  rw [Sender.next,released_bind,guard]
  split
  case isFalse => simp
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
  let e := reindex s r.exit (follows pos 0 (Classical.arbitrary _)).input.choose
  symm
  apply Fintype.expect_equiv e
  intro v
  symm
  apply SearchTape.congr
  intro j _
  let p := fun z : Rolls t t.shape.depth => plan pos v (pins,z)
  have input (z) : carried (t := t) layout r pos (e v) = (p z).input :=
    (follows pos v (pins,z)).input.choose_spec
  have ready (z) : Ready (p z).a (carried (t := t) layout r pos (e v)) := by
    rw [input z]
    exact (p z).ready
  erw [stage (s := t) nonces (Outside s t) w (layout r.column) (carried (t := t) layout r pos (e v))
    pins (fun z => (p z).a) (fun z => (p z).fit.2) ready (fun z => (p z).fit.1)
    (fun z => (follows pos v (pins,z)).table)]
  apply expect_congr rfl
  intro z _
  have value : (disclose (p z).a.c (p z).a.t w).2.1 = fun j => eval (pins j) (layout r.column) := by
    change (fun j => eval ((p z).a.c.anchors j) ((p z).a.t w)) = _
    rw [show (p z).a.c.anchors = pins from (p z).fit.1,
      show (p z).a.t w = _ from (follows pos v (pins,z)).table]
  erw [value,input z]
  rfl

end Review.Fields
