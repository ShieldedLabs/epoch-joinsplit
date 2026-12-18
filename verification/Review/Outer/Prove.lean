import Review.Outer.Terminal

/-! Standalone typed outer sender. The public equation can be chosen
after seeing the entry evaluations. Only the roots and wire messages
are published. A failed search or singular reconstruction returns none. -/
noncomputable section
namespace Review.OuterProof
open Drift Folding Ironwood Boundary Online Outer Inner Check
open FiatShamir.Blake3 (Digest)
open scoped Classical
set_option maxRecDepth 6500
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 1200000

structure Trials where
  first : List (Nonce First.shape)
  second : List (Nonce Second.shape)
  third : List (Nonce Third.shape)
  link : List Link.Trial

def full : Trials := ⟨List.finRange _,List.finRange _,List.finRange _,Link.trials⟩

variable (ids : Trials) (w : Composition.Word)
    (claim : Stamp → EntryPin → Boundary.Claim)

/-- Later stages use separate typed contexts and retain the public trial
state. Each new tree is fixed before its entry points are drawn. -/
def afterFirst (tree : FirstTree) (a : Stamp) (r : FirstResult) : Check Online.Oracle Proof := do
  let t := Link.splitColumn GF128 4 12 r.2.column
  let middle ← useAlgo (commit (n := 4) 1 rfl (encoded Second.schedule t))
  let b := { a with root := middle.digest }
  let y ← atKey (.second a b) (Sender.next (s := First.schedule) (b := Second.shape)
    (Link.splitColumn GF128 4 12) w tree r.2 ids.link ids.second)
  let u := Link.splitColumn GF128 5 7 y.result.column
  let last ← useAlgo (commit (n := 8) 2 rfl (encoded Third.schedule u))
  let c := { a with root := last.digest }
  let z ← atKey (.third a b c) (Sender.next (s := Second.schedule) (b := Third.shape)
    (Link.splitColumn GF128 5 7) t middle y.result ids.link ids.third)
  let endMsg ← atKey (.terminal a b c) (Sender.terminal u last z.result ids.link)
  pure ⟨b,c,⟨r.1.values,r.2.message,y.message,z.message,endMsg.1,y.old,z.old,endMsg.2⟩⟩

def send (tree : FirstTree) (a : Stamp) : Check Online.Oracle (Statement × Proof) := do
  let r ← (⟨first ids.first w claim a⟩ : Check Online.Oracle FirstResult)
  let p ← afterFirst ids w tree a r
  pure (⟨a,claim a r.1⟩,p)

def prove (x : Security.Public) (d : Digest) : Check Online.Oracle (Statement × Proof) := do
  let tree ← useAlgo (firstTree w)
  send ids w claim tree (Reference.stamp x ⟨d,tree.digest⟩)

theorem afterCorrect (tree : FirstTree) (a : Stamp) (r : FirstResult)
    (h : Online.Log) (built : (firstTree w).replay h = some tree) (root : a.root = tree.digest)
    (seen : (first ids.first w claim a).replay h = some (some r)) (p : Proof)
    (sent : Pass h (afterFirst ids w tree a r) p)
    (valid : (claim a r.1).holds w) (lin : (claim a r.1).quadratic = 0) :
    ∃ out, Pass h (verifier ⟨a,claim a r.1⟩ p) out := by
  obtain ⟨entryHit,firstHit,firstOK⟩ := firstCorrect ids.first w claim a h r.1 r.2 seen valid lin
  simp only [afterFirst,pass_bind,pass_use,pass_pure] at sent
  obtain ⟨middle,midBuilt,y,second,last,lastBuilt,z,third,lastMsg,terminal,rfl⟩ := sent
  let b := { a with root := middle.digest }
  let c := { a with root := last.digest }
  obtain ⟨⟨u,link₁,fold₂⟩,secondOK⟩ := Sender.nextCorrect (s := First.schedule) (b := Second.shape)
    (Link.splitColumn GF128 4 12) w tree r.2 ids.link ids.second
    (atKey (.second a b)) h _ (fun v => pass_key h (.second a b) v)
    (by decide) (by decide) (n := 4) 0 rfl a root built firstOK y second
  obtain ⟨⟨v,link₂,fold₃⟩,thirdOK⟩ := Sender.nextCorrect (s := Second.schedule) (b := Third.shape)
    (Link.splitColumn GF128 5 7) _ middle y.result ids.link ids.third
    (atKey (.third a b c)) h _ (fun q => pass_key h (.third a b c) q)
    (by decide) (by decide) (n := 4) 1 rfl b rfl midBuilt secondOK z third
  have done := Sender.terminalCorrect _ last z.result ids.link a b c h rfl lastBuilt thirdOK
    lastMsg terminal
  simp only [verifier,verifyStages,pass_bind,pass_pure]
  exact ⟨_,r.1.points,entryHit,r.2.exit,firstHit,u,link₁,y.result.exit,fold₂,
    v,link₂,z.result.exit,fold₃,z.result.column,done,rfl⟩

/-- A released proof for a true linear statement always replays on the
public verifier, for every history, including all failed work attempts. -/
theorem replay (x : Security.Public) (d : Digest) (h : Online.Log) (s : Statement) (p : Proof)
    (sent : Pass h (prove ids w claim x d) (s,p))
    (valid : s.claim.holds w) (lin : s.claim.quadratic = 0) :
    ∃ out, Pass h (verifier s p) out := by
  simp only [prove,send,pass_bind,pass_use,pass_pure,Prod.mk.injEq] at sent
  obtain ⟨tree,built,r,firstHit,_,sent,rfl,rfl⟩ := sent
  exact afterCorrect ids w claim tree _ r h built rfl firstHit _ sent valid lin

end Review.OuterProof
