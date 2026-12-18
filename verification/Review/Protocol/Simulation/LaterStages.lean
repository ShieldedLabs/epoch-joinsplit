import Review.Protocol.Simulation.LinkOrder

/-! Integrate each link with its own code, then expose the final positions. -/
noncomputable section
namespace Review.Protocol.Transcript
open Drift Ironwood Boundary Outer Binary Folding Fields OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 650000

def fixedTerminal (ids : List Link.Trial) (u : Sender.TableAt S₃) (tree : Tree S₃.logN)
    (r : Sender.Stage S₃) (pos : Query.Sample S₃)
    (pay : Log Sender.EndOracle → Sender.Last → ℝ) :=
  finishWork ids fun aux j =>
    pay (finalLog r.exit j aux pos r.column)
      (((Terminal.split r.column).2,j.winner),OuterProof.reveal (OuterProof.encoded S₃ u) tree pos)

variable (codes : Online.Setup) (k : Controls) (c : Concrete.Claim) (m : Masks) (α : F)
  (w : Composition.Word) (x : Three) (u : Attempts S₁)
  (ids : Trials) (tree : FirstTree) (a : Online.Stamp) (h : Online.Log)
  (pay : Online.Log → OuterProof.Proof → ℝ)

def afterDraws :=
  let r := (entry codes k c m α w x).result Routes.Closed w u
  let t := Link.splitColumn F 4 12 r.column
  (commit (n := 4) 1 rfl (Honest.encoded codes.second t)).expect h fun l mid =>
    let b := {a with root := mid.digest}
    𝔼 i, 𝔼 f, 𝔼 y,
    let left := k.pickLeft i f
    let xy := (x.1,y,x.2.2)
    let p := middle codes left c m α w xy u
    fixed (s := S₁) (t := S₂) ids.link codes.first 5 (Link.splitColumn F 4 12) r w tree
      ids.second w i f p (leftFamily codes k c m α w x u i f y) fun v l₂ msg =>
    let s := p.result (Outside S₁ S₂) w v
    let t' := Link.splitColumn F 5 7 s.column
    (commit (n := 8) 2 rfl (encoded S₃ t')).expect (l ++ liftLog (.second a b) l₂) fun l' endTree =>
      let e := {a with root := endTree.digest}
      𝔼 j, 𝔼 g, 𝔼 z,
      let q := last codes (left.pickRight j g) c m α w (x.1,y,z) u v
      fixed (s := S₂) (t := S₃) ids.link codes.second 2 (Link.splitColumn F 5 7) s t mid
        ids.third w j g q (rightFamily codes left c m α w xy u v j g z) fun _ l₃ msg' =>
      𝔼 pos, fixedTerminal ids.link t' endTree msg'.result pos fun l₄ endMsg =>
        pay ((l' ++ liftLog (.third a b e) l₃) ++ liftLog (.terminal a b e) l₄)
          ⟨b,e,⟨(pin w x.1.1).values,r.message,msg.message,msg'.message,endMsg.1,
            msg.old,msg'.old,endMsg.2⟩⟩

theorem afterLaw (basis : codes = setup (Honest.basis a)) :
    seen (Honest.later ids w tree a (pin w x.1.1,(entry codes k c m α w x).result Routes.Closed w u))
      h (fun l p => pay l p.1) = afterDraws codes k c m α w x u ids tree a h pay := by
  subst codes
  let codes := setup (Honest.basis a)
  have : Nonempty (StageDraw S₂) := ⟨x.2.1⟩
  have : Nonempty (StageDraw S₃) := ⟨x.2.2⟩
  simp only [Honest.later,seen_bind,commit,seen_raw,seen_pure,afterDraws]
  apply congrArg
  funext l mid
  erw [seen_at (.second _ _) _ _ _ (by simp [branch])]
  erw [nextDraws (s := S₁) (t := S₂) ids.link codes.first 5 (Link.splitColumn F 4 12) _ w tree
    ids.second w (fun i f y => middle codes (k.pickLeft i f) c m α w (x.1,y,x.2.2) u)
    (leftFamily codes k c m α w x u)]
  apply expect_congr rfl
  intro i _
  apply expect_congr rfl
  intro f _
  apply expect_congr rfl
  intro y _
  apply fixedCongr
  intro v l₂ msg eq
  rw [← eq]
  apply congrArg
  funext l' endTree
  erw [seen_at (.third _ _ _) _ _ _ (by simp [branch])]
  erw [nextDraws (s := S₂) (t := S₃) ids.link codes.second 2 (Link.splitColumn F 5 7) _ _ mid ids.third w
    (fun j g z => last codes ((k.pickLeft i f).pickRight j g) c m α w (x.1,y,z) u v)
    (rightFamily codes (k.pickLeft i f) c m α w (x.1,y,x.2.2) u v)]
  apply expect_congr rfl
  intro j _
  apply expect_congr rfl
  intro g _
  apply expect_congr rfl
  intro z _
  apply fixedCongr
  intro jobs l₃ msg' _
  erw [seen_at (.terminal _ _ _) _ _ _ (by simp [branch]),Protocol.terminalDraws]
  rfl

end Review.Protocol.Transcript
