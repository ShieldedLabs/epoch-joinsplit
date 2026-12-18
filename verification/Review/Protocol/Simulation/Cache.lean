import Review.Protocol.Simulation.FixedDraws

/-! Keep one raw compression history across all three trees. With the field
tape fixed, neither the nonce searches nor refusals change the tree contents. -/
noncomputable section
namespace Review.Protocol.Transcript
open Drift Ironwood Boundary Outer Binary Folding Fields OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 480000

open Commitment
variable {A : Type} {s t : Schedule} (p : Algo (Online.Reply .raw) A) (h : History)

theorem keep_commit (ok : Prop) (pay : History → A → ℝ) :
    (p.expect h fun l a => keep ok (pay l a)) = keep ok (p.expect h pay) := by
  induction p generalizing h with
  | done => rfl
  | query k next ih =>
    simp only [Algo.expect]
    split
    · apply ih
    · simp only [ih,keepMean]

theorem link_commit (ids : List Link.Trial) (code : RS.Code s F) (width : ℕ) (layout : Sender.Split s t.shape)
    (r : Sender.Stage s) (table : Sender.TableAt s) (tree : Tree s.logN)
    (nonces : List (Nonce t.shape)) (w : Composition.Word)
    (pos : Query.Sample s) (v : LinkWeights s) {x : StageDraw t}
    (q : Visit t x) (ok : Follows (t := t) code layout w r pos v q)
    (pay : History → A → Attempts t → Log (Online.transition s t.shape) → Sender.Next s t.shape → ℝ) :
    (p.expect h fun l a => fixed (t := t) ids code width layout r table tree nonces w pos v q ok (pay l a)) =
      fixed (t := t) ids code width layout r table tree nonces w pos v q ok
        fun jobs log y => p.expect h fun l a => pay l a jobs log y := by
  induction p generalizing h with
  | done => rfl
  | query k next ih =>
    simp only [Algo.expect]
    cases h.lookup k with
    | some y => exact ih y _
    | none =>
      dsimp only
      rw [link_average]
      exact expect_congr rfl fun y _ => ih y _

variable (k : Controls) (m : Masks) (α : F) (w : Composition.Word)
  (x : Three) (ids : Trials) (c : Concrete.Claim)
  (publicInput : Security.Public) (id : Digest) (l : Online.Log)
  (tree : Tree S₁.logN) (mid : Tree S₂.logN) (endTree : Tree S₃.logN)
  (pay : Online.Log → Outcome → ℝ)

def fromTrees :=
  let codes := setup (Honest.scalar id)
  let a := Reference.stamp publicInput ⟨id,tree.digest⟩
  let b := {a with root := mid.digest}
  let e := {a with root := endTree.digest}
  let p := entry codes k c m α w x
  work (s := S₁) ids.first S₁.shape.depth fun u =>
    keep (accepted 9 p.a First.shape.depth le_rfl [] ∧ suffix 9 x.1.1) <|
    let l₁ := liftLog (.first a) (⟨.entry,x.1.1⟩ :: (p.out Routes.Closed w u).log)
    let r := p.result Routes.Closed w u
    let q := middle codes k c m α w x u
    fixed (s := S₁) (t := S₂) ids.link codes.first 5 (Link.splitColumn F 4 12) r w tree
      ids.second w k.samples.1 k.left q (leftLink codes k c m α w x u r rfl) fun v l₂ msg =>
      let s := q.result (Outside S₁ S₂) w v
      fixed (s := S₂) (t := S₃) ids.link codes.second 2 (Link.splitColumn F 5 7) s
        (Link.splitColumn F 4 12 r.column) mid ids.third w k.samples.2.1 k.right
        (last codes k c m α w x u v) (rightLink codes k c m α w x u v s rfl) fun _ l₃ msg' =>
        fixedTerminal ids.link (Link.splitColumn F 5 7 s.column) endTree msg'.result k.samples.2.2
          fun l₄ endMsg =>
          pay ((((l ++ l₁) ++ liftLog (.second a b) l₂) ++ liftLog (.third a b e) l₃) ++
            liftLog (.terminal a b e) l₄)
            (⟨a,Fields.mixed m α w c⟩,
              ⟨b,e,⟨(pin w x.1.1).values,r.message,msg.message,msg'.message,endMsg.1,
                msg.old,msg'.old,endMsg.2⟩⟩)

attribute [local irreducible] Forest.realTree commit Honest.firstTree

theorem cacheLaw (logs : EntryLogs) (score : History → Online.Log → Outcome → ℝ)
    (agree : ∀ h l r y, SplitLog h l r → pay h y = score r l y) :
    let o := k.sender (winners x)
    let z := points m α x
    let p := plan o (Honest.scalar id) c z
    fixedDraw k m α w x ids c publicInput id l pay logs =
      ((Forest.realTree p.tape.first w LaneCodec.first).expect (Online.raw l) fun r₁ a =>
       (Forest.realTree p.tape.middle w LaneCodec.second).expect r₁ fun r₂ b =>
       (Forest.realTree p.tape.last w LaneCodec.third).expect r₂ fun r₃ e =>
         fromTrees k m α w x ids c publicInput id
           (l ++ logs.calls (Reference.stamp publicInput ⟨id,a.digest⟩) (pin w x.1.1))
           a b e (score r₃)) := by
  intro o z p
  obtain ⟨one,two,three⟩ := Honest.commitments w o id c z
  unfold fixedDraw
  apply hashCall one (.start l)
  intro a h₁ r₁ ha
  unfold fromTrees
  dsimp only
  conv_rhs =>
    enter [3,r,b]
    rw (config := {transparency := .default}) [work_commit]
  erw [work_commit]
  apply work_congr
  intro u _
  conv_rhs =>
    enter [3,r,b]
    rw (config := {transparency := .default}) [keep_commit]
  conv_rhs => rw (config := {transparency := .default}) [keep_commit]
  apply keepCongr rfl
  apply hashCall two (ha.record logs _ (pin w x.1.1) _)
  intro b h₂ r₂ hb
  conv_rhs => rw (config := {transparency := .default}) [link_commit]
  apply fixedCongr
  intro v l₂ msg _
  apply hashCall three (hb.structured (.second _ _) (by simp) l₂)
  intro e h₃ r₃ he
  apply fixedCongr
  intro jobs l₃ msg' _
  unfold fixedTerminal
  apply congrArg
  funext aux pos
  apply agree
  exact (he.structured (.third _ _ _) (by simp) _).structured (.terminal _ _ _) (by simp) _

end Review.Protocol.Transcript
