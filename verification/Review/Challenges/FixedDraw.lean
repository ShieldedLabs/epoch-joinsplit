import Review.Challenges.ProverDraw
import Review.Challenges.MoveDraw

/-! Fix all field challenges before the first commitment. Only the shared
raw oracle and work tapes remain random. The sender still makes each
commitment and records all its queries in the original order. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 400000

variable (k : Controls) (m : Masks) (α : F) (w : Composition.Word)
  (x : Three) (ids : Trials)
  (bridge : Online.Stamp → Online.EntryPin → Concrete.Claim)
  (publicInput : Security.Public) (id : Digest) (h : Online.Log)
  (pay : Online.Log → Statement × OuterProof.Proof → ℝ)

def fixedDraw (logs : EntryLogs) :=
  (firstTree w).expect h fun l tree =>
    let a := Reference.stamp publicInput ⟨id,tree.digest⟩
    let c := bridge a (pin w x.1.1)
    let p := entry k c m α w x
    work (s := S₁) ids.first S₁.shape.depth fun u =>
    let h' := l ++ logs.record a (pin w x.1.1) (p.out Routes.Closed w u).log
    let r := p.result Routes.Closed w u
    let t := Link.splitColumn F 4 12 r.column
    (commit (n := 4) 1 rfl (encoded S₂ t)).expect h' fun l' mid =>
      let b := {a with root := mid.digest}
      let q := middle k c m α w x u
      fixedLink (s := S₁) (t := S₂) ids.link (Link.splitColumn F 4 12) r w tree
        ids.second w k.samples.1 k.left q (leftLink k c m α w x u r rfl) fun v l₂ msg =>
      let s := q.result (Outside S₁ S₂) w v
      let t' := Link.splitColumn F 5 7 s.column
      (commit (n := 8) 2 rfl (encoded S₃ t')).expect (l' ++ liftLog (.second a b) l₂) fun l'' endTree =>
        let e := {a with root := endTree.digest}
        fixedLink (s := S₂) (t := S₃) ids.link (Link.splitColumn F 5 7) s t mid
          ids.third w k.samples.2.1 k.right (last k c m α w x u v)
            (rightLink k c m α w x u v s rfl) fun _ l₃ msg' =>
        fixedTerminal ids.link t' endTree msg'.result k.samples.2.2 fun l₄ endMsg =>
          pay ((l'' ++ liftLog (.third a b e) l₃) ++ liftLog (.terminal a b e) l₄)
            (⟨a,mixed m α w c⟩,
              ⟨b,e,⟨(pin w x.1.1).values,r.message,msg.message,msg'.message,endMsg.1,
                msg.old,msg'.old,endMsg.2⟩⟩)

private theorem sameCall {A : Type} {p q : Algo Online.Oracle A} {l l' : Online.Log}
    {f g : Online.Log → A → ℝ} (same : p = q) (prior : l = l')
    (next : ∀ l a, f l a = g l a) : p.expect l f = q.expect l' g := by
  rw [same,prior,show f = g from funext fun l => funext (next l)]


theorem moveDraws (logs : EntryLogs) (b : StageDraw S₂) (d : StageDraw S₃) :
    proverDraws k m α w b d ids bridge publicInput id h pay logs =
      𝔼 a, 𝔼 i, 𝔼 f, 𝔼 y, 𝔼 j, 𝔼 g, 𝔼 z, 𝔼 pos,
        fixedDraw (((k.pickLeft i f).pickRight j g).pickEnd pos) m α w (a,y,z)
          ids bridge publicInput id h pay logs := by
  -- Move terminal positions past the right link, then move all four
  -- remaining draws past the last commitment and left link.
  dsimp only [proverDraws,afterDraws]
  conv_lhs =>
    enter [3,l,tree,2,a,3,u,3,l',mid,2,i,2,f,2,y]
    conv =>
      enter [12,v,l₂,msg]
      conv =>
        enter [3,l'',endTree,2,j,2,g,2,z]
        rw (config := {transparency := .default}) [link_average]
      simp only [← OuterProof.commute]
    rw (config := {transparency := .default}) [link_average]
    arg 2; ext
    rw (config := {transparency := .default}) [link_average]
    arg 2; ext
    rw (config := {transparency := .default}) [link_average]
    arg 2; ext
    rw (config := {transparency := .default}) [link_average]

  simp (config := {maxSteps := 500000}) only [← OuterProof.commute,work_average]
  iterate 8
    apply expect_congr rfl
    intro _ _
  rename_i a _ i _ f _ y _ j _ g _ z _ pos _
  unfold fixedDraw
  apply sameCall rfl rfl
  intro l tree
  apply work_congr
  intro u _
  let stamp := Reference.stamp publicInput ⟨id,tree.digest⟩
  let c := bridge stamp (pin w a.1)
  let key := ((k.pickLeft i f).pickRight j g).pickEnd pos
  obtain ⟨log,result⟩ := entryAgree k c m α w (a,b,d) u key y z
  apply sameCall
  · rw [result]
  · rw [log]
  intro l' mid
  apply changeLink
  · exact result.symm
  · rfl
  intro v l₂ msg same
  apply sameCall
  · rw [same]
  · rfl
  intro l'' endTree
  apply changeLink
  · exact same
  · rw [result]
  intro jobs l₃ msg' _
  rw [same,result]
  rfl

end Review.Fields
