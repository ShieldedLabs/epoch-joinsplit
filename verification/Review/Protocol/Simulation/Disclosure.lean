import Review.Protocol.Simulation.Bridge

/-! Run a complete Recovery observation on the public disclosure and three
cached trees, including every failed nonce preceding each winner. -/
noncomputable section
namespace Review.Protocol.Recovery
open Drift Ironwood Boundary Composition Fields Finset Privacy.RS
open Privacy.RS.Concrete (scatter)
open FiatShamir.Blake3 (Digest)
open OuterProof (full average)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 300000
attribute [local irreducible] Finset.expect full Batching.nonces released SearchTape.draw

open Outer Commitment
variable (x : Security.Public) (d : Digest) (h : Online.Log) (I : Circuit) (L : Layout)
  (w : Word) (s : Prefix.Path) (t : Batching.Tape) (after : Follow)
  (o : Query.Sender) (z : TapeDraw)

def watchPath : RandomObserver Concrete.View := fun y a b e r =>
  let c := s.claim I L
  let v := Query.Draws.weights z
  let α := Query.Draws.alpha z
  let stamp := Reference.stamp x ⟨d,a.digest⟩
  let pin : Online.EntryPin := ⟨(plan o (Honest.scalar d) c z).first.anchors,y.2.1.2.1⟩
  let logs := s.logs I v α t y.1
  Transcript.keep (α ≠ 0)
    (Transcript.watchAt o c z full x d (h ++ logs.calls stamp pin)
      (fun out => after d (some (message I s t v α y.1 out))) true y a b e r)

private theorem kept {q : ℕ} (ok : Prop) {f : History → ℝ} (hf : Mixed q f) :
    Mixed q (fun r => Transcript.keep ok (f r)) := by
  by_cases valid : ok
  · simp only [Transcript.keep,valid,ite_true]; exact hf
  simp only [Transcript.keep,valid,ite_false]
  exact Mixed.refuse

attribute [local irreducible] Transcript.watchAt Mixed

theorem mixedPath {q : ℕ} (cap : ∀ out, Reference.maxCalls (after d (some out)) ≤ q)
    (y : Concrete.View) (a : OuterProof.Tree 20) (b : OuterProof.Tree 18) (e : OuterProof.Tree 17) :
    Mixed q (watchPath x d h I L s t after o z y a b e) := by
  unfold watchPath
  apply kept
  exact Transcript.watchMixedAt _ _ _ _ _ _ _ _ true (fun _ => cap _) _ _ _ _

def trees :=
  withReal (Online.raw h) (plan o (Honest.scalar d) (s.claim I L) z).tape w
    (watchPath x d h I L s t after o z)

attribute [local irreducible] Forest.realTree

theorem recorded (k : Controls) (v : Masks) (α : F) (r : Three) :
    let μ := Equation.dot (scatter v) w
    Transcript.keep (α ≠ 0)
      (Transcript.fixedDraw k v α w r full (s.claim I L) x d h
        (report d I s t after v α μ) (s.logs I v α t μ)) =
    trees x d h I L w s t after (k.sender (winners r)) (points v α r) := by
  intro μ
  let c := s.claim I L
  let o := k.sender (winners r)
  let z := points v α r
  let p := plan o (Honest.scalar d) c z
  let observe := fun out => after d (some (message I s t v α μ out))
  let f := fun (r : History) l out => Transcript.resume observe l out r
  have same : ∀ l l' r y, SplitLog l l' r → report d I s t after v α μ l y = f r l' y := by
    intro l l' r y ok
    let yes := fun b : Bool => if b then (1:ℝ) else 0
    exact (Post.law (observe y) ok yes).trans
      (Post.law (observe y) (resumeLog_split l' r) yes).symm
  rw [Transcript.cacheLaw k v α w r full c x d h _ _ f same]
  have hv : Query.Draws.weights (points v α r) = v := PointDraw.weights _ _ _
  have ha : Query.Draws.alpha (points v α r) = α := PointDraw.alpha _ _ _
  have hm : (p.tape.view w).1 = μ := by
    change Equation.dot (scatter (Query.Draws.weights (points v α r))) w = _
    rw [hv]
  have hp : p.first.anchors = r.1.1 := (Fields.schedule k c v α r (setup (Honest.scalar d))).1.1
  have he : (p.tape.view w).2.1.2.1 = (pin w r.1.1).values := by
    change (pin w p.first.anchors).values = _
    rw [hp]
  dsimp only [p,o,z,c] at hm hp he
  unfold trees withReal watchPath
  dsimp only
  rw [hm,hv,ha,hp,he]
  conv_rhs =>
    enter [3,r₁,a,3,r₂,b]
    rw (config := {transparency := .default}) [Transcript.keep_commit]
  conv_rhs =>
    enter [3,r₁,a]
    rw (config := {transparency := .default}) [Transcript.keep_commit]
  conv_rhs => rw (config := {transparency := .default}) [Transcript.keep_commit]
  apply Transcript.keepCongr rfl
  conv_lhs =>
    enter [3,r₁,a,3,r₂,b,3,r₃,e]
    rw (config := {transparency := .default}) [Transcript.viewLaw]
  unfold Transcript.watchAt
  rfl

theorem disclose (parent : Privacy.Trees.Parent) :
    (𝔼 v, 𝔼 α, Transcript.keep (α ≠ 0) (pathScore x d h I L w s t after v α)) =
    𝔼 k, 𝔼 y, 𝔼 z, trees x d h I L w s t after ((controls parent k).sender y) z := by
  let μ := fun v => Equation.dot (scatter v) w
  simp only [prefixScore]
  refine Eq.trans (Transcript.tapeScore parent w full (s.claim I L) x d h
    (fun v α => s.logs I v α t (μ v)) (fun v α => report d I s t after v α (μ v))) ?_
  iterate 3
    apply expect_congr rfl
    intro _ _
  rename_i k _ y _ z _
  erw [recorded,(recover y z).1,(recover y z).2]

end Review.Protocol.Recovery
