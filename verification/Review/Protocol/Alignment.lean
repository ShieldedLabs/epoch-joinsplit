import Review.Protocol.Commitments
import Review.Challenges.FieldTrace

/-! Relate the field disclosure to the sender at the two links. These
identities are pointwise, before averaging over masks or search tapes.
They do not require the two sets of sampled positions to avoid low-bit pairs. -/
noncomputable section
namespace Review.Protocol.Transcript
open Drift Ironwood Outer Binary Folding Fields
open Privacy.RS Privacy.RS.Concrete
open scoped Classical
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000

variable {s : Schedule} (a : Fields.Stage s) (w : Composition.Word)

/-- Folding the sampled lanes gives the same symbol as encoding the
folded column. This includes the basis change in the first two stages. -/
theorem linkValues (depth : s.shape.depth = 4) :
    values a (disclose a.c a.t w) =
      fun j => a.c.code.encode (Query.Running.out a.c a.t w Fin.elim0) (a.c.sample j) := by
  funext j
  rw [values, Offline.readLink]
  obtain ⟨p,k,stage⟩ := a.stage
  generalize a.c = coins, a.t = t at *
  cases stage with
  | first => exact Offline.combineFour _ _ _ _
  | second => exact Offline.combineFour _ _ _ _
  | third => contradiction

theorem opening (tree : OuterProof.Tree s.logN) :
    Fields.opening a (disclose a.c a.t w) tree =
      OuterProof.reveal (Honest.encoded a.c.code (a.t w)) tree a.c.sample := by
  unfold Fields.opening OuterProof.reveal
  congr 1
  funext j i
  rw [Honest.disclosed a.c a.t w j]

/-- The same three stages used to reconstruct a public transcript have
the actual sender's fold traces on the disclosed word. This covers the
folds inside each stage. The separate guard law filters the traces. -/
theorem foldTraces (o : Query.Sender) (c : Concrete.Claim) (z : TapeDraw) (scalar : F)
    (ids : OuterProof.Trials) (u : Attempts S₁) (v : Attempts S₂) (r : Attempts S₃)
    (one : ∀ i, (u i).Valid ids.first) (two : ∀ i, (v i).Valid ids.second)
    (three : ∀ i, (r i).Valid ids.third) :
    let codes := setup scalar
    let d := (plan o scalar c z).view w
    let a := Fields.first o c z codes
    let b := Fields.second o c z codes
    let e := Fields.third o c z codes
    let claim := initial o c z d.1
    let x := render Routes.Closed a claim d.2.1 u
    let q := Fields.link Routes.Closed a d.2.1 x (b := Second.shape)
      (Link.splitColumn F 4 12) codes.first.encode
    let y := render (Outside S₁ S₂) b q d.2.2.1 v
    let f := Fields.link (Outside S₁ S₂) b d.2.2.1 y (b := Third.shape)
      (Link.splitColumn F 5 7) codes.second.encode
    let endStage := render (Outside S₂ S₃) e f d.2.2.2.1 r
    Sent Routes.Closed a claim ids.first w x ∧
    Sent (Outside S₁ S₂) b q ids.second w y ∧
    Sent (Outside S₂ S₃) e f ids.third w endStage := by
  intro codes d a b e claim x q y f endStage
  have start := firstReady o c z d.1 codes
  have mid : Ready b q :=
    secondReadyFor o c z codes codes.first.encode (fun _ _ => rfl) claim start d.2.1 u
  have last : Ready e f :=
    thirdReadyFor o c z codes codes.second.encode (fun _ _ => rfl) q mid d.2.2.1 v
  exact ⟨stageTrace Routes.Closed a claim u ids.first w start one,
    stageTrace (Outside S₁ S₂) b q v ids.second w mid two,
    stageTrace (Outside S₂ S₃) e f r ids.third w last three⟩

end Review.Protocol.Transcript
