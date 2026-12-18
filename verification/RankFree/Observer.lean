import RankFree.RawPrivacy
import RankFree.TerminalDraw
import RankFree.LinkDraw

/-! Replay the public part of a successful outer attempt. The field view
determines all messages. Search tapes include every failed nonce. The
continuation can query the same typed oracle, including cached compression
answers. No terminal determinant is tested by the simulator. -/
noncomputable section
namespace Review.LinkShear.Transcript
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

/-- Only the two carry equations use the basis. The closing weights,
sample indices, tree paths and tape order are shared across bases. -/
def watch (d : Concrete.View) (tree : Tree 20) (mid : Tree 18) (last : Tree 17) (r : History) :=
  let a := Reference.stamp input ⟨id,tree.digest⟩
  let claim := initial o c z d.1
  let codes := setup (Honest.scalar id)
  work (s := S₁) ids.first S₁.shape.depth fun u =>
    let x := render Routes.Closed (Fields.first o c z) claim d.2.1 u
    transition (s := S₁) (t := S₂) ids.link ids.second x.exit fun aux i f v =>
      let next := Boundary.carry (s := S₁) (b := Second.shape) codes.first.encode
        (Link.splitColumn F 4 12).symm x.exit o.samples.1 (values (Fields.first o c z) d.2.1)
        (mix (Fields.first o c z) x.exit x.mix)
      let y := render (Outside S₁ S₂) (Fields.second o c z) next d.2.2.1 v
      transition (s := S₂) (t := S₃) ids.link ids.third y.exit fun aux' j g w =>
        let endClaim := Boundary.carry (s := S₂) (b := Third.shape) codes.second.encode
          (Link.splitColumn F 5 7).symm y.exit o.samples.2.1 (values (Fields.second o c z) d.2.2.1)
          (mix (Fields.second o c z) y.exit y.mix)
        let e := render (Outside S₂ S₃) (Fields.third o c z) endClaim d.2.2.2.1 w
        finishWork ids.link fun aux'' k =>
          let out := (x,y,e)
          let t : Links out := ⟨i,j,k,aux,aux',aux'',f,g⟩
          resume observe (l ++ calls o c z a mid last d out t [] [] [])
            (⟨a,claim⟩,Fields.proof o c z a tree mid last d out t) r

theorem watchMixed {q : ℕ} (cap : ∀ y, Reference.maxCalls (observe y) ≤ q)
    (d : Concrete.View) (tree : Tree 20) (mid : Tree 18) (last : Tree 17) :
    Mixed q (watch o c z ids input id l observe d tree mid last) := by
  unfold watch
  apply Mixed.stage
  intro u
  apply mixed
  intro aux i f v
  apply mixed
  intro aux' j g w
  unfold finishWork
  apply Mixed.average
  intro aux''
  apply Mixed.search
  exact fun _ => bounded observe cap _ _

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

end Review.LinkShear.Transcript
