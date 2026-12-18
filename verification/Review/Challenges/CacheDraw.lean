import Review.Challenges.Post

/-! Once a field tape is fixed, work attempts cannot affect the tables
being hashed. Share one raw history across the three commitments and
move the work searches after the commitments, preserving refusals. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000
open Commitment
variable {A : Type} {s t : Schedule} (p : Algo (Online.Reply .raw) A) (h : History)

theorem work_commit (ids : List (Nonce s.shape)) (n : ℕ)
    (pay : History → A → Jobs s n → ℝ) :
    (p.expect h fun l a => work ids n (pay l a)) =
      work ids n fun u => p.expect h fun l a => pay l a u := by
  induction p generalizing h with
  | done => rfl
  | query k next ih =>
    simp only [Algo.expect]
    cases h.lookup k with
    | some y => exact ih y _
    | none =>
      dsimp only
      rw [work_average]
      exact expect_congr rfl fun y _ => ih y _

theorem link_commit (ids : List Link.Trial) (layout : Sender.Split s t.shape)
    (r : Sender.Stage s) (table : Sender.TableAt s) (tree : Tree s.logN)
    (nonces : List (Nonce t.shape)) (w : Composition.Word)
    (pos : Query.Sample s) (v : LinkWeights s) {x : StageDraw t}
    (q : Visit t x) (ok : Follows (t := t) layout w r pos v q)
    (pay : History → A → Attempts t → Log (Online.transition s t.shape) → Sender.Next s t.shape → ℝ) :
    (p.expect h fun l a => fixedLink (t := t) ids layout r table tree nonces w pos v q ok (pay l a)) =
      fixedLink (t := t) ids layout r table tree nonces w pos v q ok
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

theorem terminal_congr (ids : List Link.Trial) (u : Sender.TableAt S₃) (tree : Tree S₃.logN)
    (r : Sender.Stage S₃) (pos : Query.Sample S₃)
    (f g : Log Sender.EndOracle → Sender.Last → ℝ)
    (eq : ∀ l y, f l y = g l y) :
    fixedTerminal ids u tree r pos f = fixedTerminal ids u tree r pos g := by
  rw [show f = g from funext fun l => funext (eq l)]

abbrev Outcome := Statement × OuterProof.Proof

theorem hashCall {q : Algo Online.Oracle A} {l l' : Online.Log}
    {r : History} {hash : Algo (Online.Reply .raw) A}
    {f : Online.Log → A → ℝ} {g : History → A → ℝ}
    (same : scope .raw hash = q) (ok : SplitLog l l' r)
    (eq : ∀ a h' r', SplitLog h' l' r' → f h' a = g r' a) :
    q.expect l f = hash.expect r g := by
  rw [← same]
  exact SplitLog.run _ ok f g eq

variable (k : Controls) (m : Masks) (α : F) (w : Composition.Word)
  (x : Three) (ids : Trials) (c : Concrete.Claim)
  (publicInput : Security.Public) (id : Digest) (l : Online.Log)
  (tree : Tree S₁.logN) (mid : Tree S₂.logN) (endTree : Tree S₃.logN)
  (pay : Online.Log → Outcome → ℝ)

def fromTrees :=
  let a := Reference.stamp publicInput ⟨id,tree.digest⟩
  let b := {a with root := mid.digest}
  let e := {a with root := endTree.digest}
  let p := entry k c m α w x
  work (s := S₁) ids.first S₁.shape.depth fun u =>
    let l₁ := liftLog (.first a) (⟨.entry,x.1.1⟩ :: (p.out Routes.Closed w u).log)
    let r := p.result Routes.Closed w u
    let q := middle k c m α w x u
    fixedLink (s := S₁) (t := S₂) ids.link (Link.splitColumn F 4 12) r w tree
      ids.second w k.samples.1 k.left q (leftLink k c m α w x u r rfl) fun v l₂ msg =>
      let s := q.result (Outside S₁ S₂) w v
      fixedLink (s := S₂) (t := S₃) ids.link (Link.splitColumn F 5 7) s
        (Link.splitColumn F 4 12 r.column) mid ids.third w k.samples.2.1 k.right
        (last k c m α w x u v) (rightLink k c m α w x u v s rfl) fun _ l₃ msg' =>
        fixedTerminal ids.link (Link.splitColumn F 5 7 s.column) endTree msg'.result k.samples.2.2
          fun l₄ endMsg =>
          pay ((((l ++ l₁) ++ liftLog (.second a b) l₂) ++ liftLog (.third a b e) l₃) ++
            liftLog (.terminal a b e) l₄)
            (⟨a,mixed m α w c⟩,
              ⟨b,e,⟨(pin w x.1.1).values,r.message,msg.message,msg'.message,endMsg.1,
                msg.old,msg'.old,endMsg.2⟩⟩)

/-- The first cache and entry points precede the choice of equation.
Their projections ignore every coefficient of that equation. -/
theorem beforeClaim (o : Query.Sender) (z : Query.Draws Query.OOD.count) :
    let pre := o.plan ⟨0,0⟩ z
    let p := o.plan c z
    Forest.realTree pre.tape.first w LaneCodec.first = Forest.realTree p.tape.first w LaneCodec.first ∧
    pre.first.anchors = p.first.anchors := by
  intro pre p
  have same : Forest.contents pre.tape.first w = Forest.contents p.tape.first w := by
    funext i
    unfold Forest.contents
    split
    · rename_i small
      let j : S₁.Position := ⟨i,small⟩
      exact (encodedAt (s := S₁) (by decide) (by decide) pre.first Plan.start w rfl j).symm.trans
        (encodedAt (s := S₁) (by decide) (by decide) p.first Plan.start w rfl j)
    · rfl
  refine ⟨?_,rfl⟩
  unfold Forest.realTree
  rw [same]

abbrev Bridge := Online.Stamp → Online.EntryPin → Concrete.Claim

/-- The entry query and the two search histories use disjoint contexts.
Each slice keeps its original order, including any earlier calls. -/
theorem SplitLog.record {h l : Online.Log} {r : History} (ok : SplitLog h l r)
    (logs : EntryLogs) (a : Online.Stamp) (e : Online.EntryPin)
    (folds : Log (Online.Reply (.first a))) :
    SplitLog (h ++ logs.record a e folds)
      ((l ++ logs.calls a e) ++ liftLog (.first a) (⟨.entry,e.points⟩ :: folds)) r := by
  have step := (((ok.structured (.first a) (by simp) [⟨.entry,e.points⟩]).structured
    (.inner a e) (by simp) logs.inner).structured (.bridge a e) (by simp) logs.bridge).structured
    (.first a) (by simp) folds
  simp only [EntryLogs.record,EntryLogs.calls,List.append_assoc,liftLog,List.map_singleton,List.singleton_append] at step ⊢
  refine ⟨step.raw,?_⟩
  intro c ne
  refine (step.other c ne).trans ?_
  by_cases eq : c = .first a
  · subst c
    simp [Family.slice,Family.select,List.filterMap_map,Function.comp_def]
  · simp [Family.slice,Family.select,Ne.symm eq]

theorem cacheLaw (bridge : Bridge) (logs : EntryLogs) (score : History → Online.Log → Outcome → ℝ)
    (agree : ∀ h l r y, SplitLog h l r → pay h y = score r l y) :
    let o := k.sender (winners x)
    let z := points m α x
    let pre := o.plan ⟨0,0⟩ z
    fixedDraw k m α w x ids bridge publicInput id l pay logs =
      ((Forest.realTree pre.tape.first w LaneCodec.first).expect (Online.raw l) fun r₁ a =>
       let c := bridge (Reference.stamp publicInput ⟨id,a.digest⟩) (pin w pre.first.anchors)
       let t := (o.plan c z).tape
       (Forest.realTree t.middle w LaneCodec.second).expect r₁ fun r₂ b =>
       (Forest.realTree t.last w LaneCodec.third).expect r₂ fun r₃ e =>
         fromTrees k m α w x ids c publicInput id
           (l ++ logs.calls (Reference.stamp publicInput ⟨id,a.digest⟩) (pin w pre.first.anchors))
           a b e (score r₃)) := by
  intro o z pre
  have one := (Forest.commitments o ⟨0,0⟩ w z).1
  unfold fixedDraw
  apply hashCall one (.start l)
  intro a h₁ r₁ ha
  have pins : pre.first.anchors = x.1.1 := (schedule k ⟨0,0⟩ m α x).1.1
  let c := bridge (Reference.stamp publicInput ⟨id,a.digest⟩) (pin w x.1.1)
  obtain ⟨two,three⟩ := (Forest.commitments o c w z).2
  dsimp only
  rw [pins]
  unfold fromTrees
  dsimp only
  conv_rhs =>
    enter [3,r,b]
    rw (config := {transparency := .default}) [work_commit]
  erw [work_commit]
  apply work_congr
  intro u _
  apply hashCall two (ha.record logs _ (pin w x.1.1) _)
  intro b h₂ r₂ hb
  erw [link_commit]
  apply fixedLink_congr
  intro v l₂ msg _
  apply hashCall three (hb.structured (.second _ _) (by simp) l₂)
  intro e h₃ r₃ he
  apply fixedLink_congr
  intro jobs l₃ msg' _
  apply terminal_congr
  intro l₄ endMsg
  apply agree
  exact (he.structured (.third _ _ _) (by simp) l₃).structured (.terminal _ _ _) (by simp) l₄

end Review.Fields
