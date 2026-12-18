import Review.Challenges.OnlineDraw

/-! Conditional on the first four folds, run both remaining commitments,
both links and the terminal opening. The history includes all prior
queries and the failed nonce attempts of every successful search. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

variable (k : Controls) (c : Concrete.Claim) (m : Masks) (α : F)
  (w : Composition.Word) (x : Three) (u : Attempts S₁)
  (ids : Trials) (tree : FirstTree) (a : Online.Stamp) (h : Online.Log)
  (pay : Online.Log → OuterProof.Proof → ℝ)

def afterDraws :=
  let r := (entry k c m α w x).result Routes.Closed w u
  let t := Link.splitColumn F 4 12 r.column
  (commit (n := 4) 1 rfl (encoded S₂ t)).expect h fun l mid =>
    let b := {a with root := mid.digest}
    𝔼 i, 𝔼 f, 𝔼 y,
    let left := k.pickLeft i f
    let xy := (x.1,y,x.2.2)
    let p := middle left c m α w xy u
    fixedLink (s := S₁) (t := S₂) ids.link (Link.splitColumn F 4 12) r w tree
      ids.second w i f p (leftFamily k c m α w x u i f y) fun v l₂ msg =>
    let s := p.result (Outside S₁ S₂) w v
    let t' := Link.splitColumn F 5 7 s.column
    (commit (n := 8) 2 rfl (encoded S₃ t')).expect (l ++ liftLog (.second a b) l₂) fun l' endTree =>
      let e := {a with root := endTree.digest}
      𝔼 j, 𝔼 g, 𝔼 z,
      let q := last (left.pickRight j g) c m α w (x.1,y,z) u v
      fixedLink (s := S₂) (t := S₃) ids.link (Link.splitColumn F 5 7) s t mid
        ids.third w j g q (rightFamily left c m α w xy u v j g z) fun _ l₃ msg' =>
      𝔼 pos, fixedTerminal ids.link t' endTree msg'.result pos fun l₄ endMsg =>
        pay ((l' ++ liftLog (.third a b e) l₃) ++ liftLog (.terminal a b e) l₄)
          ⟨b,e,⟨(pin w x.1.1).values,r.message,msg.message,msg'.message,endMsg.1,
            msg.old,msg'.old,endMsg.2⟩⟩

theorem afterLaw :
    seen (afterFirst ids w tree a (pin w x.1.1,(entry k c m α w x).result Routes.Closed w u))
      h pay = afterDraws k c m α w x u ids tree a h pay := by
  have : Nonempty (StageDraw S₂) := ⟨x.2.1⟩
  have : Nonempty (StageDraw S₃) := ⟨x.2.2⟩
  simp only [afterFirst,seen_bind,commit,seen_raw,seen_pure,afterDraws]
  apply congrArg
  funext l mid
  erw [seen_at (.second _ _) _ _ _ (by simp [branch])]
  erw [nextDraws (s := S₁) (t := S₂) ids.link (Link.splitColumn F 4 12) _ w tree
    ids.second w (fun i f y => middle (k.pickLeft i f) c m α w (x.1,y,x.2.2) u)
    (leftFamily k c m α w x u)]
  apply expect_congr rfl
  intro i _
  apply expect_congr rfl
  intro f _
  apply expect_congr rfl
  intro y _
  apply fixedLink_congr
  intro v l₂ msg eq
  rw [← eq]
  apply congrArg
  funext l' endTree
  erw [seen_at (.third _ _ _) _ _ _ (by simp [branch])]
  erw [nextDraws (s := S₂) (t := S₃) ids.link (Link.splitColumn F 5 7) _ _ mid ids.third w
    (fun j g z => last ((k.pickLeft i f).pickRight j g) c m α w (x.1,y,z) u v)
    (rightFamily (k.pickLeft i f) c m α w (x.1,y,x.2.2) u v)]
  apply expect_congr rfl
  intro j _
  apply expect_congr rfl
  intro g _
  apply expect_congr rfl
  intro z _
  apply fixedLink_congr
  intro jobs l₃ msg' _
  erw [seen_at (.terminal _ _ _) _ _ _ (by simp [branch]),terminalDraws]
  rfl

end Review.Fields
