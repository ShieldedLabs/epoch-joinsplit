import Review.Protocol.GuardLog
import Review.Protocol.Send
import Review.Challenges.LinkDraw

/-! Independent-challenge law at a link. Keep the previous encoder
in the opening, the carried equation and the position readings. -/
noncomputable section
namespace Review.Protocol.Transcript
open Drift Ironwood Boundary Outer Binary Folding Fields
open Privacy.RS Privacy.RS.Concrete Finset
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000

variable {s t : Schedule}

def transition (ids : List Link.Trial) (nonces : List (Nonce t.shape))
    (x : State F s.shape 0) (use : Link.Tape → Sampling s → MixTape s x → Attempts t → ℝ) :=
  𝔼 aux, SearchTape.draw ids (fun i => SearchTape.draw ids (fun j =>
    work (s := t) nonces t.shape.depth (use aux i j)) (fun _ => 0)) (fun _ => 0)


def carry (code : RS.Code s F) (layout : Sender.Split s t.shape) (r : Sender.Stage s)
    (pos : Query.Sample s) (v : Mix s r) :=
  Boundary.carry (s := s) (b := t.shape) code.encode layout.symm r.exit pos
    (fun j => code.encode (r.column Fin.elim0) (pos j)) v

structure Follows (code : RS.Code s F) (layout : Sender.Split s t.shape) (w : Composition.Word)
    (r : Sender.Stage s) (pos : Query.Sample s) (weights : LinkWeights s)
    {y : StageDraw t} (p : Visit t y) : Prop where
  table : p.a.t w = layout r.column
  input : ∃ cnt : r.exit.count = s.shape.fresh 0,
    carry (t := t) code layout r pos (reindex s r.exit cnt weights) = p.input

variable (ids : List Link.Trial) (code : RS.Code s F) (width : ℕ)
variable [Nonempty (Query.Sample s)] (layout : Sender.Split s t.shape) (r : Sender.Stage s)

private theorem defer {A : Type} [Fintype A] [Nonempty A]
    (b : Prop) [Decidable b] (f : A → ℝ) :
    (if b then 𝔼 i, f i else 0) = 𝔼 i, if b then f i else 0 := by
  by_cases h : b <;> simp [h]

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
    (follows : ∀ pos v x, Follows (t := t) code layout w r pos v (plan pos v x))
    (pay : Log (Online.transition s t.shape) → Sender.Next s t.shape → ℝ)


def fixed (nonces : List (Nonce t.shape)) (w : Composition.Word)
    (pos : Query.Sample s) (v : LinkWeights s) {x : StageDraw t} (p : Visit t x)
    (ok : Follows (t := t) code layout w r pos v p)
    (observe : Attempts t → Log (Online.transition s t.shape) → Sender.Next s t.shape → ℝ) :=
  if suffix width x.1 then
    transition (s := s) (t := t) ids nonces r.exit fun aux i j jobs =>
      if accepted width p.a t.shape.depth le_rfl (outgoing r.exit) then
        let d := disclose p.a.c p.a.t w
        let weights := reindex s r.exit ok.input.choose v
        let old := OuterProof.reveal (Honest.encoded code u) tree pos
        observe jobs (history (p.out (Outside s t) w jobs) i aux (r.exit,⟨x.1,d.2.1⟩) pos weights j)
          ⟨d.2.1,i.winner,j.winner,⟨old,fun z => code.encode (r.column Fin.elim0) (pos z)⟩,
            p.result (Outside s t) w jobs⟩
      else 0
  else 0

theorem nextDraws [Nonempty (StageDraw t)] :
    released (Honest.next (s := s) (b := t.shape) code width layout u tree r ids nonces) pay =
      𝔼 pos, 𝔼 v, 𝔼 x, fixed (t := t) ids code width layout r u tree nonces w pos v
        (plan pos v x) (follows pos v x) (fun _ => pay) := by
  unfold fixed transition
  simp only [defer]
  rw [Honest.next,released_bind,released_ask,order]
  apply expect_congr rfl
  intro pins _
  simp only [released_bind,releaseGuard,List.nil_append]
  by_cases ok : suffix width pins
  swap
  · simp [ok]
  simp only [ok,ite_true,released_pure,List.append_nil,Sender.positions,Sender.weights]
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
  have input (z) : carry (t := t) code layout r pos (e v) = (p z).input :=
    (follows pos v (pins,z)).input.choose_spec
  have ready (z) : Ready (p z).a (carry (t := t) code layout r pos (e v)) := by
    rw [input z]
    exact (p z).ready
  erw [stageDraws (u := t) (Outside s t) width nonces w (layout r.column) (carry (t := t) code layout r pos (e v))
    pins (fun z => (p z).a) (fun z => (p z).fit.2) ready (fun z => (p z).fit.1)
    (fun z => (follows pos v (pins,z)).table) (outgoing r.exit)]
  apply expect_congr rfl
  intro z _
  have value : (disclose (p z).a.c (p z).a.t w).2.1 = fun j => eval (pins j) (layout r.column) := by
    change (fun j => eval ((p z).a.c.anchors j) ((p z).a.t w)) = _
    rw [show (p z).a.c.anchors = pins from (p z).fit.1,
      show (p z).a.t w = _ from (follows pos v (pins,z)).table]
  erw [value,input z]
  rfl

end Review.Protocol.Transcript
