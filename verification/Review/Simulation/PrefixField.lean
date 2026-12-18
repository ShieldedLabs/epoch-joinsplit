import Review.Challenges.TestLoss
import Review.Simulation.RecoveryHybrid
import Review.Simulation.PrefixScore

/-! For a fixed public prefix and bridge work tape, reconstruct the
entire observation using the field disclosure and the three trees.
The observer can still query the same compression history. -/
noncomputable section
namespace Review.Prefix
open Drift Ironwood Boundary OuterProof Fields Finset Privacy.RS
open Composition Outer Commitment
open Privacy.RS.Concrete (scatter)
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000
attribute [local irreducible] full Finset.expect
variable (x : Security.Public) (id : Digest) (h : Online.Log) (I : Circuit) (L : Layout)
  (w : Word) (s : Path) (t : Batching.Tape) (after : F → Follow)
  (o : Query.Sender) (z : Query.Draws Query.OOD.count)

def watchPath : RandomObserver Concrete.View := fun d a =>
  let stamp := Reference.stamp x ⟨id,a.digest⟩
  let c := s.claim I L
  let e : Online.EntryPin := ⟨(o.plan c z).first.anchors,d.2.1.2.1⟩
  let v := Query.Draws.weights z
  let α := Query.Draws.alpha z
  let logs := s.logs I v α t d.1
  watch o c z full x id (h ++ logs.calls stamp e)
    (fun out => after α id (some (s.proof I v α t d.1 out))) d a

def trees :=
  let p := o.plan (s.claim I L) z
  (Forest.realTree p.tape.first w LaneCodec.first).expect (Online.raw h) fun r₁ a =>
  (Forest.realTree p.tape.middle w LaneCodec.second).expect r₁ fun r₂ b =>
  (Forest.realTree p.tape.last w LaneCodec.third).expect r₂ fun r₃ e =>
    watchPath x id h I L s t after o z (p.view w) a b e r₃

def report (v : Masks) (α : F) (μ : F) (log : Online.Log) (out : Outcome) :=
  yes log (after α id (some (s.proof I v α t μ out)))

theorem recorded (k : Controls) (v : Masks) (α : F) (r : Three) :
    let μ := Outer.Equation.dot (scatter v) w
    fixedDraw k v α w r full (fun _ _ => s.claim I L) x id h
      (report id I s t after v α μ) (s.logs I v α t μ) =
      trees x id h I L w s t after (k.sender (winners r)) (points v α r) := by
  intro μ
  let c := s.claim I L
  let observe := fun out => after α id (some (s.proof I v α t μ out))
  let f := fun (r : Commitment.History) l out =>
    𝔼 u : (Post.coins (observe out)).carrier,
      (Post.run (observe out) u l).expect r fun _ yes => if yes then (1:ℝ) else 0
  erw [cacheLaw k v α w r full x id h _ _ _ f
    (fun _ _ _ y ok => Post.law (observe y) ok (fun yes => if yes then 1 else 0))]
  simp only [trees,watchPath,watch_split]
  rw [(beforeClaim w c (k.sender (winners r)) (points v α r)).1]
  conv_lhs =>
    enter [3,r₁,a,3,r₂,b,3,r₃,e]
    rw (config := {transparency := .default}) [viewLaw]
  have hv : Query.Draws.weights (points v α r) = v := PointDraw.weights _ _ _
  have ha : Query.Draws.alpha (points v α r) = α := PointDraw.alpha _ _ _
  have hm : ((k.sender (winners r) |>.plan c (points v α r)).view w).1 = μ := by
    change Outer.Equation.dot (scatter (Query.Draws.weights (points v α r))) w = _
    rw [hv]
  simp only [c] at hm
  rw [hm,hv,ha,(beforeClaim w (s.claim I L) (k.sender (winners r)) (points v α r)).2]
  rfl

theorem disclose (parent : Privacy.Trees.Parent) :
    (𝔼 v, 𝔼 α,
      s.resume I v α t (Outer.Equation.dot (scatter v) w)
        (outer x id h I L w (fun l p => yes l (after α id (some p))))) =
      𝔼 k, 𝔼 r, 𝔼 draws, trees x id h I L w s t after ((controls parent k).sender r) draws := by
  let μ := fun v => Outer.Equation.dot (scatter v) w
  simp only [resume]
  refine Eq.trans (tapeScore parent w full (fun _ _ => s.claim I L) x id h
    (fun v α => s.logs I v α t (μ v)) (fun v α => report id I s t after v α (μ v))
    (fun v α _ _ => Fields.mixed v α w (s.claim I L)) (fun _ _ _ _ => rfl)) ?_
  apply expect_congr rfl
  intro k _
  apply expect_congr rfl
  intro r _
  apply expect_congr rfl
  intro draws _
  erw [recorded, (recover r draws).1, (recover r draws).2]

def simulated :=
  let c := s.claim I L
  𝔼 draws, 𝔼 m, withSim (Online.raw h) (o.plan c draws).tape (c.dummy + scatter m)
    (watchPath x id h I L s t after o draws)

/-- The continuation can inspect the multiplier, in particular to
suppress release at zero. Account for the field release tests separately. -/
structure Cache (log : Online.Log) (q : ℕ) : Prop where
  clean : (Online.raw log).Clean
  safe : Safe LaneCodec.iv (Online.raw log)
  budget : (Online.raw log).length + q ≤ 2^63

theorem Cache.empty : Cache [] (2^63) := ⟨.empty,Forest.safeNil _,by change 0 + _ ≤ _; simp⟩

theorem pathPrivacy {q : ℕ} (prior : Cache h q) (valid : ∀ m, (s.claim I L).claim.holds (w + scatter m))
    (cap : ∀ α p, Reference.maxCalls (after α id (some p)) ≤ q) :
    |(𝔼 draws, 𝔼 m, trees x id h I L (w + scatter m) s t after o draws) -
      simulated x id h I L s t after o| ≤ 1 / 2^128 + loss o (s.claim I L) := by
  apply randomPrivacy o (s.claim I L) w (Online.raw h) prior.clean prior.safe
    (watchPath x id h I L s t after o) valid prior.budget
  intro draws d a b e
  unfold watchPath
  exact watchMixed _ _ _ _ _ _ _ _ (fun _ => cap _ _) d a b e

end Review.Prefix
