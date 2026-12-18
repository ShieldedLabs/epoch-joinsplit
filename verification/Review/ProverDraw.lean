import Review.AfterDraw

/-! The whole independent sender, including its three calls to the raw
commitment oracle. Only structured field draws are regrouped. The
payoff can inspect the history as well as the published proof. -/
noncomputable section
namespace Review.Fields
open DriftLab Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

variable (k : Controls) (m : Masks) (α : F) (w : Composition.Word)
  (b : StageDraw S₂) (d : StageDraw S₃) (ids : Trials)
  (bridge : Online.Stamp → Online.EntryPin → Concrete.Claim)
  (publicInput : Security.Public) (id : Digest) (h : Online.Log)
  (pay : Online.Log → Statement × OuterProof.Proof → ℝ)

/-- The initial choices for later links and folds can be arbitrary.
Each is replaced by its actual draw before use. -/
def proverDraws :=
  (firstTree w).expect h fun l tree =>
    let a := Reference.stamp publicInput ⟨id,tree.digest⟩
    𝔼 x : StageDraw S₁, work (s := S₁) ids.first S₁.shape.depth fun u =>
      let c := bridge a (pin w x.1)
      let p := entry k c m α w (x,b,d)
      let h' := l ++ liftLog (.first a) (⟨.entry,x.1⟩ :: (p.out Routes.Closed w u).log)
      afterDraws k c m α w (x,b,d) u ids tree a h' fun l' proof =>
        pay l' (⟨a,mixed m α w c⟩,proof)

theorem proverLaw (claim : Online.Stamp → Online.EntryPin → Boundary.Claim)
    (eq : ∀ a p, claim a (pin w p) = mixed m α w (bridge a (pin w p))) :
    seen (prove ids w claim publicInput id) h pay =
      proverDraws k m α w b d ids bridge publicInput id h pay := by
  simp only [prove,send,seen_bind,seen_pure,proverDraws,firstTree,commit,seen_raw]
  apply congrArg
  funext l tree
  let a := Reference.stamp publicInput ⟨id,tree.digest⟩
  unfold seen
  erw [firstDraws k m α w b d a ids.first l claim (bridge a) (eq a)]
  apply expect_congr rfl
  intro x _
  apply work_congr
  intro u _
  dsimp only
  erw [eq a x.1,initial_eq k m α w _ (x,b,d)]
  let c := bridge a (pin w x.1)
  let p := entry k c m α w (x,b,d)
  let h' := l ++ liftLog (.first a) (⟨.entry,x.1⟩ :: (p.out Routes.Closed w u).log)
  exact afterLaw k c m α w (x,b,d) u ids tree a h' (fun l' proof =>
    pay l' (⟨a,mixed m α w c⟩,proof))

end Review.Fields
