module
public import Ironwood.Inner.Bounds
public import Ironwood.Inner.Word
public import Ironwood.Inner.Replay
public import Ironwood.Inner.Terminal

/-! Packed-witness statement and ideal work-tag security for an arbitrary
sound consumer. No commitment, bridge, encoding or folding parameters occur. -/
@[expose] public section
noncomputable section
namespace Ironwood.Inner
open Drift Binary BinaryR1CS
open scoped Classical

variable {H D : Type} {N s t : ℕ}
  (I : Instance H (N*128) (7+s) t) (fixed : H → Bits (N*128)) (later : D → Type)
  (pow : Work) (tries : Query H GF128 D N s t → List Attempts.Label)

def satisfies (h : H) (w : Frobenius.Words GF128 N) :=
  statement I fixed h (Frobenius.unpack gf128TraceBasis w)

theorem satisfies_pack (h : H) (w : Bits (N*128)) :
    satisfies I fixed h (Frobenius.pack gf128TraceBasis w) ↔ statement I fixed h w := by
  rw [satisfies,Frobenius.unpack_pack]

section Public
variable {F : Type} [Field F] [Fintype F] [CharP F 2]

/-- Both the queries and the output coefficients can be computed without
reading the opening. This holds before replacing an admissible query with
a work-tagged trial. -/
theorem public_reduction (other : H → Bits (N*128)) (P : Prefix F)
    (nodes : LaneSkip.Nodes F) (B : Frobenius.Basis F) :
    (protocol P I fixed nodes later B).reduce = (protocol P I other nodes later B).reduce := by
  let r := reply H F N s t later
  let o := BinaryR1CS.ToPacked.oracle (H := H) (N := N) (b := 7+s+t) nodes (extra (H := H) F s t later)
  have sc (j : ℕ) :
      (Sumcheck.rounds (source I fixed nodes) (Replies (H := H) (b := 7+s+t) nodes r) j).reduce =
      (Sumcheck.rounds (source I other nodes) (Replies (H := H) (b := 7+s+t) nodes r) j).reduce := by
    induction j with
    | zero => rfl
    | succ j ih =>
      funext x m
      let step := Sumcheck.round (source I fixed nodes) (Replies (H := H) (b := 7+s+t) nodes r) j
      exact congrArg (fun next => (step.reduce x m.1).bind fun y => next y m.2) ih
  have fr (j : ℕ) :
      (Frobenius.rounds B fixed (publicHolds I) o j).reduce =
      (Frobenius.rounds B other (publicHolds I) o j).reduce := by
    induction j with
    | zero => rfl
    | succ j ih =>
      funext x m
      let step := Frobenius.round B fixed (publicHolds I) o j
      exact congrArg (fun next => (step.reduce x m.1).bind fun y => next y m.2) ih
  dsimp only [o] at fr
  dsimp only [r] at sc
  simp only [protocol,Sumcheck.plain,Frobenius.protocol,Reduction.repack,Reduction.compose,sc,fr]
  rfl

theorem tagged_public (other : H → Bits (N*128)) :
    (tagged pow I fixed later tries).reduce = (tagged pow I other later tries).reduce := by
  simp only [tagged,Attempts.protocol,inner,public_reduction I fixed later other]
end Public

variable [∀ q, Nonempty (later q)] [∀ q, Fintype (later q)]

/-- Extract the packed witness directly from the continuation. Extraction
does not need to run any inner prover or recover the transcript pads. -/
theorem packed_knowledge {Y V M : Type} {accept : Y → Prop}
    (tail : Reduction (O := Raw (H := H) (N := N) (s := s) (t := t) pow later)
      (.input (Attempts.lifted (Frobenius.output gf128TraceBasis fixed (publicHolds I)))
        (Option (Frobenius.Words GF128 N))) (.output accept V) M)
    (tailCost : Log (Raw (H := H) (N := N) (s := s) (t := t) pow later) → ℝ)
    (hs : Sound tail tailCost) :
    let R := tagged pow I fixed later tries
    KnowledgeSound (satisfies I fixed) (R.compose tail).verify
      (fun l h m => ((R.reduce h m.1).replay l).bind (fun y => tail.extract l y m.2 ()))
      (fun l => Log.weightedCount (fun k => cost pow k.1) l + tailCost l) := by
  have eq : price (H := H) (N := N) (s := s) (t := t) pow later =
      fun k => cost pow k.1 := funext (price_eq pow later)
  have h := (tagged_sound pow I fixed later tries).compose hs
  rw [eq] at h
  apply h.knowledge
  intro l x m w ext ok
  simp only [Reduction.compose,bind,Option.bind_eq_some_iff] at ext
  obtain ⟨y,hit,W,ex,back⟩ := ext
  have e : Frobenius.unpack gf128TraceBasis W = w := Option.some.inj back
  exact ⟨W,by rw [hit]; exact ex,by rw [satisfies,e]; exact ok⟩

end Ironwood.Inner
