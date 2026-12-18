import RankFree.Acceptance
import RankFree.Extract
import Review.Sender.RecoveryComplete

/-! Run the inner program and bridge between the first commitment and
the first fold. The prover and verifier use the same typed history.
Only the analysis retains the exit alongside the transmitted proof. -/
noncomputable section
namespace Review.LinkShear.Recovery
open Drift Ironwood Boundary Check Composition Outer Online
open OuterProof (Tree FirstTree FirstResult full fullDistinct fullEnough entry)
open Reference (CommitmentId stamp)
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000

abbrev Message := CommitmentId × Proof
abbrev Receipt := Message × Terminal.Exit F

variable (L : Layout) (I : Circuit) (w : Word) (make : Attempt.InnerProgram)

def finish (tree : FirstTree) (a : Stamp) (pin : EntryPin) (m : InnerProof)
    (r : Batching.Result) : Check Online.Oracle Receipt := do
  require (suffix 9 pin.points)
  let claim := L.claim I r.batch r.alpha
  let start := Folding.start (s := First.shape) claim pin.points pin.values
  let y ← atKey (.first a) (rounds Routes.Closed 9 full.first First.shape.depth start w [])
  let p ← Honest.later full w tree a (pin,y)
  pure ((⟨a.state,a.root⟩,⟨⟨a.state,p.1.second.root⟩,⟨a.state,p.1.third.root⟩,
    m,r.proof,p.1.stages⟩),p.2)

def send (tree : FirstTree) (a : Stamp) : Check Online.Oracle Receipt := do
  let pin ← useAlgo (entry w a)
  let (m,z) ← atKey (.inner a pin) make
  let r ← atKey (.bridge a pin) (Batching.send Batching.nonces (L.opening I w) z)
  finish L I w tree a pin m r

def attempt (x : Security.Public) (d : Digest) : Check Online.Oracle Receipt := do
  let tree ← useAlgo (Honest.firstTree w d)
  send L I w make tree (stamp x ⟨d,tree.digest⟩)

def prove (x : Security.Public) (d : Digest) : Check Online.Oracle Message := do
  let z ← attempt L I w make x d
  pure z.1

private theorem shape (tree : FirstTree) (a : Stamp) (r : FirstResult) (h : Online.Log)
    (p : OuterProof.Proof × Terminal.Exit F) (sent : Pass h (Honest.later full w tree a r) p) :
    p.1.second = {a with root := p.1.second.root} ∧ p.1.third = {a with root := p.1.third.root} ∧
    p.1.stages.entryValues = r.1.values := by
  simp only [Honest.later,pass_bind,pass_pure] at sent
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := sent
  exact ⟨rfl,rfl,rfl⟩

variable {C : R1CS.ChipCircuit} (dims : Dimensions C) (x : Security.Public)

theorem replay (ok : Attempt.Correct L (binary dims x) w make) (d : Digest)
    (h : Online.Log) (p : Message) (e : Terminal.Exit F)
    (sent : Pass h (attempt L (binary dims x) w make x d) (p,e)) (reg : Terminal.regular e) :
    ∃ out, Pass h (verify (key dims) L (x,p.1) p.2) out := by
  simp only [attempt,send,finish,pass_bind,pass_use,pass_key,pass_pure,pass_require,Prod.mk.injEq] at sent
  obtain ⟨tree,built,pin,seen,⟨m,z⟩,made,r,bridge,_,guard,y,folded,q,last,rfl,rfl⟩ := sent
  let a := stamp x ⟨d,tree.digest⟩
  let c := L.claim (binary dims x) r.batch r.alpha
  obtain ⟨inner,valid⟩ := ok _ _ _ made
  obtain ⟨⟨eq,checked⟩,holds⟩ := Batching.replay _ _ _ _ _ bridge
  have yes : c.holds w := (L.claim_iff _ _ _ _).mpr (holds valid)
  have entryOk := (OuterProof.entryExact w a h pin seen c yes).1
  rw [pass_key,pass_ask] at entryOk
  have played : Pass h (Honest.attempt full w (fun _ _ => c) x d) ((⟨a,c⟩,q.1),q.2) := by
    simp only [Honest.attempt,Honest.send,pass_bind,pass_key,pass_use,pass_pure]
    refine ⟨tree,built,(pin,y),?_,q,last,rfl⟩
    rw [entry,Algo.replay,Option.bind_eq_some_iff] at seen
    obtain ⟨points,_,hit⟩ := seen
    rw [Algo.replay,Option.some.injEq] at hit
    subst pin
    simp only [Honest.initial,pass_bind,pass_require,pass_ask,pass_pure]
    exact ⟨points,entryOk,(),guard,y,folded,rfl⟩
  obtain ⟨out,outer⟩ := Honest.replay full w (fun _ _ => c) x d h _ _ _ played yes rfl reg
  obtain ⟨second,third,values⟩ := shape w tree a (pin,y) h q last
  simp only [LinkShear.verifier,OuterProof.verifier,pass_bind,pass_key,pass_ask] at outer
  obtain ⟨points,hp,stages⟩ := outer
  have same : points = pin.points := Option.some.inj (hp.symm.trans entryOk)
  subst points
  refine ⟨out,?_⟩
  have k : key dims = matrices (binary dims x) := rfl
  simp only [verify,Review.check,k,inner_eq,pass_bind,pass_key,pass_ask,pass_pure]
  refine ⟨pin.points,entryOk,?_⟩
  dsimp only at values
  rw [values]
  refine ⟨computed z,⟨z,inner,rfl⟩,(⟨r.batch,eq⟩,r.alpha),checked,?_⟩
  have affineClaim : affine (equation L x (computed z) r.batch r.alpha) = c := by
    dsimp only at eq
    rw [← eq,show equation L x (computed r.batch.response.plan) r.batch r.alpha = _ from
      funext (equation_eq dims L x r.batch r.alpha)]
    exact coefficients (L.compile (binary dims x) r.batch r.alpha)
  rw [affineClaim]
  rw [second,third] at stages
  exact stages

open OuterProof (once rawBind stageBind scopedBind returnMap)
attribute [local irreducible] Tree.build

theorem oncePerKey (unique : Sender.unique (fun _ => True) make.run) (d : Digest) :
    once (fun k => Honest.tag k = some d) (attempt L I w make x d).run := by
  dsimp only [attempt,Honest.firstTree,OuterProof.commit]
  apply rawBind
  intro tree
  let a := stamp x ⟨d,tree.digest⟩
  unfold send
  refine ⟨rfl,fun points => ?_⟩
  dsimp only [Algo.bind]
  refine stageBind _ _ _ _ (by exact nofun) (fun i => ⟨rfl,nofun⟩) unique ?_
  rintro ⟨m,z⟩
  refine stageBind _ _ _ _ (by exact nofun) (fun i => ⟨⟨rfl,nofun⟩,nofun⟩)
    (Batching.once _ _ _ Batching.distinct) ?_
  intro r
  unfold finish
  generalize suffix 9 _ = test
  by_cases ok : test
  · simp only [require,ite_eq_left ok]
    apply scopedBind (.first a) _ _ _ (by exact nofun)
    · apply LinkShear.uniqueRounds _ _ _ fullDistinct.1
      intro k i h _
      refine ⟨⟨⟨rfl,?_⟩,nofun⟩,nofun⟩
      simp only [a,ne_eq,Sigma.mk.injEq,heq_eq_eq,true_and]
      rintro rfl
      cases h
    rintro (_|y)
    · trivial
    apply returnMap
    apply Honest.laterOnce full fullDistinct w tree a _ <;> intros <;>
      exact ⟨⟨⟨⟨rfl,nofun⟩,nofun⟩,nofun⟩,nofun⟩
  · simp only [require,ite_eq_right ok]
    trivial

end Review.LinkShear.Recovery
