import Review.Sender.BridgeLaw
import Review.Challenges.SearchDraw

/-! Expose the independent draws used by the bridge. The history still
includes all unsuccessful work trials before the winning nonce. -/
noncomputable section
namespace Review.Batching
open Fields Finset
open Drift Ironwood Boundary Inner InnerCheck Composition Check
open Privacy.RS
open Privacy.RS.Concrete (scatter)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5000
set_option maxHeartbeats 650000
attribute [local irreducible] Finset.expect work released nonces SearchTape.draw

abbrev Tape := SearchTape UInt32 256 GF128
variable (ids : List UInt32)

def samples (pay : GF128 → Pair → Masks → GF128 → Tape → ℝ) :=
  𝔼 u : GF128, if u ≠ 0 then
    𝔼 ad : Pair, 𝔼 weights : Masks, 𝔼 α : GF128,
      SearchTape.draw ids (fun t => if α ≠ 0 then pay u ad weights α t else 0) (fun _ => 0)
  else 0

theorem samplesMean {M : Type} [Fintype M] (pay : M → GF128 → Pair → Masks → GF128 → Tape → ℝ) :
    (𝔼 m, samples ids (pay m)) =
      samples ids (fun u ad weights α t => 𝔼 m, pay m u ad weights α t) := by
  unfold samples
  rw [expect_comm]
  apply expect_congr rfl
  intro u _
  by_cases hu : u ≠ 0
  · simp only [ite_eq_left hu]
    rw [expect_comm]
    apply expect_congr rfl
    intro ad _
    rw [expect_comm]
    apply expect_congr rfl
    intro weights _
    rw [expect_comm]
    apply expect_congr rfl
    intro α _
    rw [← SearchTape.average]
    apply SearchTape.congr
    intro t _
    split <;> simp
  · simp [hu]

variable (z : Plan) (xy : Pair)

def batch (u : GF128) (ad : Pair) (weights : Masks) (μ : GF128) : Batch :=
  ⟨⟨z,u,xy.1,xy.2⟩,ad.1,ad.2,scatter weights,μ⟩

def recorded (b : Batch) (weights : Masks) (α : GF128) (t : Tape) : History :=
  [⟨.respond b.response.plan,b.response.u⟩,⟨.mix b.response,(b.a,b.d)⟩,
    ⟨.weights b.response.plan.origin,weights⟩] ++
    t.log (O := Composition.Answer) (.mask b) (fun _ => Equiv.refl (Fin 256 × GF128)) α

private theorem guard (p : Prop) [Decidable p] (pay : History → Unit → ℝ) :
    released (Check.require p) pay = if p then pay [] () else 0 := by
  by_cases ok : p <;> simp [released,Check.require,logged,ok]

theorem factor (m : Masks) (pay : History → Result → ℝ) :
    released (simulate m ids z xy) pay =
      samples ids fun u ad weights α t =>
        let b := batch z xy u ad weights (Outer.Equation.dot (scatter weights) (scatter m))
        pay (recorded b weights α t) ⟨b,t.winner,α⟩ := by
  rw [simulate,released_bind,released_ask,samples]
  apply expect_congr rfl
  intro u _
  rw [released_bind,guard]
  split
  · rw [released_bind,released_ask]
    apply expect_congr rfl
    intro ad _
    rw [released_bind,released_ask]
    apply expect_congr rfl
    intro weights _
    rw [released_bind,work]
    erw [SearchTape.success (m := 256) (A := GF128)]
    apply expect_congr rfl
    intro α _
    apply SearchTape.congr
    intro t _
    rw [released_bind,guard]
    split
    · rw [released_pure]
      simp only [List.append_nil,List.nil_append,List.singleton_append]
      rfl
    · rfl
  · rfl

end Review.Batching
