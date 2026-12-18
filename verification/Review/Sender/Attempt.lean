import Review.Sender.Batching
import Review.Outer.Refusal
import Review.Proof.Verifier

/-! Recovery on one typed log. The inner sender is a local oracle program.
It receives the first commitment and entry pin in its oracle context.
The bridge, all three outer stages and the verifier run on the same log. -/
noncomputable section
namespace Review.Attempt
open Drift Ironwood Boundary Check Composition OuterProof Outer Online
open FiatShamir.Blake3 (Digest)
open Outer.Family (slice)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 650000

abbrev InnerProgram := Check Draw (InnerProof × Plan)

variable (L : Layout) (I : Circuit) (w : Word) (make : InnerProgram)

def finish (tree : FirstTree) (a : Stamp) (pin : EntryPin) (m : InnerProof)
    (r : Batching.Result) : Check Online.Oracle Reference.Proof := do
  let start := Folding.start (s := First.shape) (L.claim I r.batch r.alpha) pin.points pin.values
  let y ← atKey (.first a) (Sender.rounds Routes.Closed full.first First.shape.depth start w)
  let p ← afterFirst full w tree a (pin,y)
  pure ⟨⟨a.state,a.root⟩,⟨a.state,p.second.root⟩,⟨a.state,p.third.root⟩,m,r.proof,p.stages⟩

/-- Both encodings share the entry, inner proof and bridge. The continuation
chooses the outer stages and which parts of their result to retain. -/
def send {A : Type} (next : FirstTree → Stamp → EntryPin → InnerProof → Batching.Result → Check Online.Oracle A)
    (tree : FirstTree) (a : Stamp) : Check Online.Oracle A := do
  let pin ← useAlgo (entry w a)
  let (m,z) ← atKey (.inner a pin) make
  let r ← atKey (.bridge a pin) (Batching.send Batching.nonces (L.opening I w) z)
  next tree a pin m r

def prove (x : Security.Public) (id : Digest) : Check Online.Oracle Reference.Proof := do
  let tree ← useAlgo (firstTree w)
  send L I w make (finish L I w) tree (Reference.stamp x ⟨id,tree.digest⟩)

def Correct :=
  ∀ h m z, Pass h make (m,z) →
    Pass h (verifyInner I m) z ∧ Batching.Valid (L.opening I w) z

private theorem firstHit (a : Stamp) (h : Online.Log) (pin : EntryPin)
    (seen : (entry w a).replay h = some pin) (c : Boundary.Claim) (y)
    (folded : Pass (slice h (.first a)) (Sender.rounds Routes.Closed full.first First.shape.depth
      (Folding.start (s := First.shape) c pin.points pin.values) w) y) :
    (OuterProof.first full.first w (fun _ _ => c) a).replay h = some (some (pin,y)) := by
  rw [entry,Algo.replay,Option.bind_eq_some_iff] at seen
  obtain ⟨points,hit,eq⟩ := seen
  rw [Algo.replay,Option.some.injEq] at eq
  subst pin
  rw [OuterProof.first,localFirst,scope,Algo.replay,hit,Option.bind_some,scope_replay]
  change Pass _ (_ >>= _) _
  rw [pass_bind]
  exact ⟨y,folded,(pass_pure _ _ _).mpr rfl⟩

private theorem shape (tree : FirstTree) (a : Stamp) (r : FirstResult) (h : Online.Log)
    (p : OuterProof.Proof) (sent : Pass h (afterFirst full w tree a r) p) :
    p.second = {a with root := p.second.root} ∧ p.third = {a with root := p.third.root} ∧
    p.stages.entryValues = r.1.values := by
  simp only [afterFirst,pass_bind,pass_pure] at sent
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := sent
  exact ⟨rfl,rfl,rfl⟩

variable {C : R1CS.ChipCircuit} (d : Dimensions C) (x : Security.Public)

theorem replay (ok : Correct L (binary d x) w make) (id : Digest)
    (h : Online.Log) (p : Reference.Proof)
    (sent : Pass h (prove L (binary d x) w make x id) p) :
    ∃ out, Pass h (check (key d) L x p) out := by
  rw [check_eq]
  simp only [prove,send,finish,pass_bind,pass_use,pass_key,pass_pure] at sent
  obtain ⟨tree,built,pin,seen,⟨m,z⟩,made,r,bridge,y,folded,q,last,rfl⟩ := sent
  let a := Reference.stamp x ⟨id,tree.digest⟩
  let c := L.claim (binary d x) r.batch r.alpha
  obtain ⟨inner,valid⟩ := ok _ _ _ made
  obtain ⟨⟨eq,checked⟩,holds⟩ := Batching.replay _ _ _ _ _ bridge
  have yes : c.holds w := (L.claim_iff _ _ _ _).mpr (holds valid)
  have first := firstHit w a h pin seen c y folded
  obtain ⟨out,outer⟩ := afterCorrect full w (fun _ _ => c) tree a (pin,y) h built rfl
    first q last yes rfl
  obtain ⟨second,third,values⟩ := shape w tree a (pin,y) h q last
  have entryOk := (entryExact w a h pin seen c yes).1
  simp only [OuterProof.verifier,pass_bind,pass_key,pass_ask] at outer
  obtain ⟨points,hp,stages⟩ := outer
  rw [pass_key,pass_ask] at entryOk
  have same : points = pin.points := Option.some.inj (hp.symm.trans entryOk)
  subst points
  refine ⟨out,?_⟩
  simp only [Reference.verify,pass_bind,pass_key,pass_ask]
  refine ⟨pin.points,entryOk,?_⟩
  dsimp only at values
  rw [values]
  refine ⟨z,inner,(⟨r.batch,eq⟩,r.alpha),checked,?_⟩
  rw [second,third] at stages
  exact stages

end Review.Attempt
