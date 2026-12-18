import Review.Challenges.CacheDraw

/-! Given the field view and the three caches, draw only work tapes and
auxiliary sampling tapes. The release checks, ordered structured history
and proof then use public data only. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1600000
open Commitment

variable (o : Query.Sender) (c : Concrete.Claim) (z : Query.Draws Query.OOD.count)
  (ids : Trials) (publicInput : Security.Public) (id : Digest) (l : Online.Log)
  (tree : Tree S₁.logN) (mid : Tree S₂.logN) (endTree : Tree S₃.logN)
  (pay : Online.Log → Outcome → ℝ)

def publicWork (d : Concrete.View) :=
  let a := Reference.stamp publicInput ⟨id,tree.digest⟩
  let claim := initial o c z d.1
  work (s := S₁) ids.first S₁.shape.depth fun u =>
    let x := render Routes.Closed (first o c z) claim d.2.1 u
    linkWork (s := S₁) (t := S₂) ids.link ids.second x.exit fun aux i f v =>
      let q := link Routes.Closed (first o c z) d.2.1 x (b := Second.shape) (Link.splitColumn F 4 12)
      let y := render (Outside S₁ S₂) (second o c z) q d.2.2.1 v
      linkWork (s := S₂) (t := S₃) ids.link ids.third y.exit fun aux' j g r =>
        let b := link (Outside S₁ S₂) (second o c z) d.2.2.1 y (b := Third.shape) (Link.splitColumn F 5 7)
        let e := render (Outside S₂ S₃) (third o c z) b d.2.2.2.1 r
        endWork ids.link e.exit fun aux'' k =>
          let out := (x,y,e)
          let t : Links out := ⟨i,j,k,aux,aux',aux'',f,g⟩
          pay (l ++ calls o c z a mid endTree d out t [] [] [])
            (⟨a,claim⟩,Fields.proof o c z a tree mid endTree d out t)

variable (k : Controls) (m : Masks) (α : F) (w : Composition.Word) (x : Three)

private theorem atExit {s : Schedule} {y : StageDraw s} {D : Type} (O : D → Type)
    (w : Composition.Word) (a : Visit s y) (u : Attempts s) (v : LinkWeights s)
    (pos : 0 < s.shape.depth) (control : a.a.r = rounds (closing y) v)
    (cnt : (a.result O w u).exit.count = s.shape.fresh 0) :
    reindex s (a.result O w u).exit cnt v =
      mix a.a (a.out O w u).exit (a.out O w u).mix := by
  obtain ⟨_,eq⟩ := weightsAtExit O a.a u a.input (disclose a.a.c a.a.t w) pos y v control
  exact eq.symm

theorem viewLaw :
    let o := k.sender (winners x)
    let z := points m α x
    fromTrees k m α w x ids c publicInput id l tree mid endTree pay =
      publicWork o c z ids publicInput id l tree mid endTree pay ((o.plan c z).view w) := by
  intro o z
  unfold publicWork fromTrees
  dsimp only
  rw [initial_eq k m α w c x]
  apply work_congr
  intro u _
  unfold fixedLink fixedTerminal
  have d₁ : ((o.plan c z).view w).2.1 = disclose (first o c z).c (first o c z).t w := rfl
  have d₂ : ((o.plan c z).view w).2.2.1 = disclose (second o c z).c (second o c z).t w := rfl
  have d₃ : ((o.plan c z).view w).2.2.2.1 = disclose (third o c z).c (third o c z).t w := rfl
  rw [d₁,d₂,d₃]
  refine congrArg (linkWork (s := S₁) (t := S₂) ids.link ids.second
    ((entry k c m α w x).out Routes.Closed w u).exit) ?_
  funext aux i f v
  refine congrArg (linkWork (s := S₂) (t := S₃) ids.link ids.third
    ((middle k c m α w x u).out (Outside S₁ S₂) w v).exit) ?_
  funext aux' j g r
  refine congrArg (endWork ids.link ((last k c m α w x u v).out (Outside S₂ S₃) w r).exit) ?_
  funext aux'' pos
  have firstPin : x.1.1 = (o.plan c z).first.anchors := (schedule k c m α x).1.1.symm
  have midPin : x.2.1.1 = (o.plan c z).second.anchors := (schedule k c m α x).2.1.1.symm
  have endPin : x.2.2.1 = (o.plan c z).third.anchors := (schedule k c m α x).2.2.1.symm
  rw [midPin,endPin]
  simp only [firstPin,
    atExit Routes.Closed w (entry k c m α w x) u k.left (by decide) rfl,
    atExit (Outside S₁ S₂) w (middle k c m α w x u) v k.right (by decide) rfl]
  dsimp only [calls,Fields.proof,Sender.Next.message]
  simp only [d₁,d₂,d₃]
  simp only [List.nil_append,List.append_assoc]
  simp only [opening_eq (first o c z) w tree (by decide) (by decide) rfl,
    opening_eq (second o c z) w mid (by decide) (by decide) rfl,
    opening_eq (third o c z) w endTree (by decide) (by decide) rfl,
    values_eq (first o c z) w rfl (encode_eq (s := S₁) (by decide) (by decide)),
    values_eq (second o c z) w rfl (encode_eq (s := S₂) (by decide) (by decide))]
  dsimp only [Visit.result,Visit.out,Visit.send,Transcript.result,last,middle,entry]
  subst o z
  rfl

end Review.Fields
