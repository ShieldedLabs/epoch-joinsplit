import Review.Challenges.PublicWork

/-! After the bridge equation is chosen, the field view and three cached
trees suffice to reproduce the structured prover and every subsequent
online observation. The choice can depend on the stamp and first evaluations. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 240000
open Commitment

variable (o : Query.Sender) (c : Concrete.Claim) (z : Query.Draws Query.OOD.count)
    (w : Composition.Word) (ids : Trials) (publicInput : Security.Public) (id : Digest)
    (l : Online.Log) (observe : Outcome → Algo Online.Oracle Bool)

/-- Keep all structured answers. The compression history already contains
the observer's prior raw calls followed by the three tree computations. -/
def resumeLog (l : Online.Log) (r : History) : Online.Log :=
  l.filter (fun e => e.input.1 ≠ .raw) ++ liftLog .raw r

open Outer.Family in
theorem resumeLog_split (l : Online.Log) (r : History) : SplitLog (resumeLog l r) l r := by
  induction r using List.reverseRecOn with
  | append_singleton r e ih =>
    rcases e with ⟨k,a⟩
    simpa only [resumeLog,liftLog,List.map_append,List.map_singleton,List.append_assoc] using ih.query k a
  | nil =>
    simp only [resumeLog,liftLog,List.map_nil,List.append_nil]
    induction l using List.reverseRecOn with
    | nil => exact SplitLog.start []
    | append_singleton l e ih =>
      rcases e with ⟨⟨c,k⟩,a⟩
      by_cases eq : c = .raw
      · subst c
        simp [List.filter_append]
        exact ⟨ih.raw,fun b ne => (ih.other b ne).trans (Family.other l a (Ne.symm ne)).symm⟩
      simp [List.filter_append,eq]
      exact ⟨(Family.other _ a eq).trans ih.raw,fun b ne => by
        have kept := ih.other b ne
        simp only [slice,List.filterMap_append] at kept ⊢
        exact congrArg (· ++ _) kept⟩

def watch (d : Concrete.View) (a : Tree 20) (b : Tree 18) (e : Tree 17) (r : History) :=
  publicWork o c z ids publicInput id l a b e (fun h y =>
    (observe y).expect (resumeLog h r) fun _ yes => if yes then 1 else 0) d

theorem watch_split (d : Concrete.View) (a : Tree 20) (b : Tree 18) (e : Tree 17) :
    watch o c z ids publicInput id l observe d a b e = fun r =>
      publicWork o c z ids publicInput id l a b e (fun h y =>
        𝔼 u : (Post.coins (observe y)).carrier,
          (Post.run (observe y) u h).expect r fun _ yes => if yes then 1 else 0) d := by
  funext r
  unfold watch
  apply congrArg (fun pay => publicWork o c z ids publicInput id l a b e pay d)
  funext h y
  exact Post.law (observe y) (resumeLog_split h r) (fun yes => if yes then 1 else 0)

variable (bridge : Bridge)

def fieldGame :=
  let pre := o.plan ⟨0,0⟩ z
  (Forest.realTree pre.tape.first w LaneCodec.first).expect (Online.raw l) fun r₁ a =>
  let c := bridge (Reference.stamp publicInput ⟨id,a.digest⟩) (pin w pre.first.anchors)
  let p := o.plan c z
  (Forest.realTree p.tape.middle w LaneCodec.second).expect r₁ fun r₂ b =>
  (Forest.realTree p.tape.last w LaneCodec.third).expect r₂ fun r₃ e =>
    watch o c z ids publicInput id l observe (p.view w) a b e r₃

theorem fieldLaw (k : Controls) (m : Masks) (α : F) (x : Three) :
    fixedDraw k m α w x ids bridge publicInput id l
      (fun h y => (observe y).expect h fun _ yes => if yes then 1 else 0) .empty =
    fieldGame (k.sender (winners x)) (points m α x) w ids publicInput id l observe bridge := by
  let score := fun (r : History) h y =>
    𝔼 u : (Post.coins (observe y)).carrier,
      (Post.run (observe y) u h).expect r fun _ yes => if yes then (1:ℝ) else 0
  rw [cacheLaw k m α w x ids publicInput id l _ bridge .empty score
    (fun _ _ _ y ok => Post.law (observe y) ok (fun yes => if yes then 1 else 0))]
  simp only [EntryLogs.calls,EntryLogs.empty,liftLog,List.map_nil,List.append_nil]
  simp only [fieldGame,watch_split]
  conv_lhs =>
    enter [3,r₁,a,3,r₂,b,3,r₃,e]
    rw (config := {transparency := .default}) [viewLaw]

end Review.Fields
