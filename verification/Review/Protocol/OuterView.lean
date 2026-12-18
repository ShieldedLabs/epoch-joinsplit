import Review.Protocol.RawPrivacy
import Review.Protocol.TerminalDraw
import Review.Protocol.LinkDraw

/-! Replay the public part of a successful outer attempt. The field view
determines all messages. Search tapes include every failed nonce. The
continuation can query the same typed oracle, including cached compression
answers. No terminal determinant is tested by the simulator. -/
noncomputable section
namespace Review.Protocol.Transcript
open Drift Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset Fields Commitment
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 900000

variable {s t : Schedule}

theorem mixed {q : ℕ} (ids : List Link.Trial) (nonces : List (Nonce t.shape))
    (x : State F s.shape 0)
    (pay : Link.Tape → Sampling s → MixTape s x → Attempts t → History → ℝ)
    (ok : ∀ a b c d, Mixed q (pay a b c d)) :
    Mixed q (fun r => transition ids nonces x fun a b c d => pay a b c d r) := by
  apply Mixed.average
  intro a
  apply Mixed.search
  intro b
  apply Mixed.search
  intro c
  exact Mixed.stage nonces _ _ (ok a b c)

section Replay
variable (o : Query.Sender) (c : Concrete.Claim) (z : TapeDraw)
    (ids : Trials) (input : Security.Public) (id : Digest) (l : Online.Log)
    (observe : Outcome → Algo Online.Oracle Bool)

def resume (h : Online.Log) (y : Outcome) (r : History) :=
  (observe y).expect (resumeLog h r) fun _ yes => if yes then 1 else 0

theorem bounded {q : ℕ} (cap : ∀ y, Reference.maxCalls (observe y) ≤ q)
    (h : Online.Log) (y : Outcome) : Mixed q (resume observe h y) := by
  refine ⟨Post.coins (observe y),fun u => Post.run (observe y) u h,fun u => (Post.budget _ u h).trans (cap _),?_⟩
  exact fun r => Post.law (observe y) (resumeLog_split h r) (fun yes => if yes then 1 else 0)

/-- Recovery enforces each local release test in the sender's order.
The standalone comparison supplies its field test at the top level. -/
def gate (active : Bool) (ok : Prop) (v : ℝ) :=
  if active then if ok then v else 0 else v

theorem gateMixed {q : ℕ} (active : Bool) (ok : Prop) {f : History → ℝ}
    (hf : Mixed q f) : Mixed q (fun r => gate active ok (f r)) := by
  cases active
  · exact hf
  by_cases h : ok
  · simpa only [gate,ite_true,h] using hf
  · simpa only [gate,ite_true,h,ite_false] using (Mixed.refuse (q := q))

/-- Only the two carry equations use the basis. The closing weights,
sample indices, tree paths and tape order are shared across bases. -/
def playback (guarded : Bool) (pay : Online.Log → Outcome → ℝ)
    (d : Concrete.View) (tree : Tree 20) (mid : Tree 18) (last : Tree 17) :=
  let a := Reference.stamp input ⟨id,tree.digest⟩
  let claim := initial o c z d.1
  let codes := setup (Honest.scalar id)
  let one := Fields.first o c z codes
  let two := Fields.second o c z codes
  let three := Fields.third o c z codes
  work (s := S₁) ids.first S₁.shape.depth fun u =>
    gate guarded (accepted 9 one S₁.shape.depth le_rfl [] ∧ suffix 9 one.c.anchors) <|
    let x := render Routes.Closed one claim d.2.1 u
    gate guarded (suffix 5 two.c.anchors) <|
    transition (s := S₁) (t := S₂) ids.link ids.second x.exit fun aux i f v =>
      gate guarded (accepted 5 two S₂.shape.depth le_rfl (outgoing x.exit)) <|
      let next := Fields.link Routes.Closed one d.2.1 x (b := Second.shape)
        (Link.splitColumn F 4 12) codes.first.encode
      let y := render (Outside S₁ S₂) two next d.2.2.1 v
      gate guarded (suffix 2 three.c.anchors) <|
      transition (s := S₂) (t := S₃) ids.link ids.third y.exit fun aux' j g w =>
        gate guarded (accepted 2 three S₃.shape.depth le_rfl (outgoing y.exit)) <|
        let endClaim := Fields.link (Outside S₁ S₂) two d.2.2.1 y (b := Third.shape)
          (Link.splitColumn F 5 7) codes.second.encode
        let e := render (Outside S₂ S₃) three endClaim d.2.2.2.1 w
        finishWork ids.link fun aux'' k =>
          let out := (x,y,e)
          let t : Links out := ⟨i,j,k,aux,aux',aux'',f,g⟩
          pay (l ++ calls o c z a mid last d out t [] [] [] codes)
            (⟨a,claim⟩,Fields.proof o c z a tree mid last d out t codes)

def watchAt (guarded : Bool) (d : Concrete.View) (tree : Tree 20) (mid : Tree 18)
    (last : Tree 17) (r : History) :=
  playback o c z ids input id l guarded (fun h y => resume observe h y r) d tree mid last

def watch := watchAt o c z ids input id l observe false

theorem watchMixedAt (guarded : Bool) {q : ℕ} (cap : ∀ y, Reference.maxCalls (observe y) ≤ q)
    (d : Concrete.View) (tree : Tree 20) (mid : Tree 18) (last : Tree 17) :
    Mixed q (watchAt o c z ids input id l observe guarded d tree mid last) := by
  unfold watchAt playback
  apply Mixed.stage
  intro u
  apply gateMixed
  apply gateMixed
  apply mixed
  intro aux i f v
  apply gateMixed
  apply gateMixed
  apply mixed
  intro aux' j g w
  apply gateMixed
  unfold finishWork
  apply Mixed.average
  intro aux''
  apply Mixed.search
  exact fun _ => bounded observe cap _ _

theorem watchMixed {q : ℕ} (cap : ∀ y, Reference.maxCalls (observe y) ≤ q)
    (d : Concrete.View) (tree : Tree 20) (mid : Tree 18) (last : Tree 17) :
    Mixed q (watch o c z ids input id l observe d tree mid last) :=
  watchMixedAt o c z ids input id l observe false cap d tree mid last

end Replay

attribute [local irreducible] Finset.expect

variable (o : Query.Sender) (c : Concrete.Claim) (ids : Trials)
    (input : Security.Public) (l : Online.Log) (observe : Digest → Outcome → Algo Online.Oracle Bool)

/-- Score the released proof. A refused attempt contributes zero here. -/
def real (x : Composition.Word) :=
  𝔼 d, 𝔼 z, if release o z then 𝔼 m,
    withReal (Online.raw l) (plan o (Honest.scalar d) c z).tape (x + scatter m)
      (watch o c z ids input d l (observe d)) else 0

def simulate :=
  𝔼 d, 𝔼 z, if release o z then 𝔼 m,
    withSim (Online.raw l) (plan o (Honest.scalar d) c z).tape (c.dummy + scatter m)
      (watch o c z ids input d l (observe d)) else 0

private theorem splitId (pay : Digest → ℝ) :
    (𝔼 d, pay d) = 𝔼 t, 𝔼 a : F, pay (LaneCodec.bits a,t) :=
  (Honest.uniform pay).trans (expect_comm _ _ _)

/-- The observer sees the full trial identifier, including the basis
scalar. All three commitments share the caller's compression table. -/
theorem privacy (x : Composition.Word) (valid : ∀ m, c.lhs (x + scatter m) = c.rhs)
    (clean : (Online.raw l).Clean) (safe : Safe LaneCodec.iv (Online.raw l))
    {q : ℕ} (queries : (Online.raw l).length + q ≤ 2^63)
    (cap : ∀ d y, Reference.maxCalls (observe d y) ≤ q) :
    |real o c ids input l observe x - simulate o c ids input l observe| ≤ 95 / 2^128 := by
  unfold real simulate
  rw [splitId,splitId]
  simp only [Honest.scalar,Equiv.symm_apply_apply]
  refine (OuterProof.average _ _ (fun _ => 95 / 2^128) ?_).trans (Fintype.expect_const _).le
  intro t
  exact rawPrivacy (Online.raw l) c x o 0 (fun a z =>
    watch o c z ids input (LaneCodec.bits a,t) l (observe (LaneCodec.bits a,t)))
    valid clean safe queries (fun _ z => watchMixed o c z ids input _ l _ (cap _))

end Review.Protocol.Transcript
