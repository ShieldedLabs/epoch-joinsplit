import Review.Protocol.Simulation.LaterStages
import Review.Protocol.Prefix
import Review.Simulation.PrefixScore
import Review.Challenges.CacheDraw

/-! Score the first commitment and the guarded folds after a fixed public
prefix. The entry, inner and bridge calls keep their original keys. -/
noncomputable section
namespace Review.Protocol.Transcript
open Drift Ironwood Boundary Outer Binary Folding Fields OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 780000

def keep (ok : Prop) (v : ℝ) := if ok then v else 0

theorem keepMean {A : Type} [Fintype A] [Nonempty A] (ok : Prop) (f : A → ℝ) :
    keep ok (𝔼 i, f i) = 𝔼 i, keep ok (f i) := by
  by_cases h : ok <;> simp [keep,h]

theorem keepCongr {p q : Prop} {f g : ℝ}
    (eq : p = q) (same : f = g) : keep p f = keep q g := by rw [eq,same]

variable (k : Controls) (m : Masks) (α : F) (w : Composition.Word)
  (b : StageDraw S₂) (d : StageDraw S₃) (ids : Trials) (c : Concrete.Claim)
  (publicInput : Security.Public) (id : Digest) (h : Online.Log)
  (pay : Online.Log → Outcome → ℝ) (logs : EntryLogs)

def startScore :=
  (Honest.firstTree w id).expect h fun l tree =>
    let a := Reference.stamp publicInput ⟨id,tree.digest⟩
    𝔼 p : Pins F First.shape,
      let e := pin w p
      let base := Folding.start (s := First.shape) (Fields.mixed m α w c) p e.values
      released (Protocol.rounds Routes.Closed 9 ids.first First.shape.depth base w []) fun log r =>
        keep (suffix 9 p)
          (seen (Honest.later ids w tree a (e,r)) (l ++ logs.record a e log) fun h' proof =>
            pay h' (⟨a,Fields.mixed m α w c⟩,proof.1))

def proverDraws :=
  let codes := setup (Honest.scalar id)
  (Honest.firstTree w id).expect h fun l tree =>
    let a := Reference.stamp publicInput ⟨id,tree.digest⟩
    𝔼 x : StageDraw S₁, work (s := S₁) ids.first S₁.shape.depth fun u =>
      let p := entry codes k c m α w (x,b,d)
      let h' := l ++ logs.record a (pin w x.1) (p.out Routes.Closed w u).log
      keep (accepted 9 p.a First.shape.depth le_rfl [] ∧ suffix 9 x.1)
        (afterDraws codes k c m α w (x,b,d) u ids tree a h' fun l' proof =>
          pay l' (⟨a,Fields.mixed m α w c⟩,proof))

theorem startLaw :
    startScore m α w ids c publicInput id h pay logs =
      proverDraws k m α w b d ids c publicInput id h pay logs := by
  let codes := setup (Honest.scalar id)
  unfold startScore proverDraws
  apply congrArg
  funext l tree
  dsimp only
  conv_rhs => rw [← univ_product_univ,expect_product]
  apply expect_congr rfl
  intro p _
  let visit := fun r : Rolls S₁ S₁.shape.depth => entry codes k c m α w ((p,r),b,d)
  erw [stageDraws (u := S₁) Routes.Closed 9 ids.first w w (Fields.mixed m α w c) p
    (fun r => (visit r).a) (fun r => (visit r).fit.2) (fun r => (visit r).ready)
    (fun r => (visit r).fit.1) (fun _ => rfl)]
  apply expect_congr rfl
  intro r _
  apply work_congr
  intro u _
  dsimp only
  let a := Reference.stamp publicInput ⟨id,tree.digest⟩
  let h' := l ++ logs.record a (pin w p) ((visit r).out Routes.Closed w u).log
  have later := afterLaw codes k c m α w ((p,r),b,d) u ids tree a h'
    (fun h' proof => pay h' (⟨a,Fields.mixed m α w c⟩,proof)) rfl
  erw [later]
  unfold keep
  rw [← ite_and]
  congr 1

end Review.Protocol.Transcript
