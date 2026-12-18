import Boundary.Compression.OuterTree
import Boundary.Compression.OuterGame

/-! A level hashes its available pairs in order. A missing sibling
marks a failure after that prefix. The next level starts only when the
current one is complete. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Tree
open Drift Security Speculation Drift.Frontier
open Commitment (Layout)
open scoped Classical
set_option maxHeartbeats 830000
set_option maxRecDepth 5800

abbrev Pairs := List (Pair Digest) × Option (List Digest)

def push (p : Pair Digest) (r : Pairs) : Pairs := (p::r.1,r.2)

def plan : List (Node Digest) → List Digest → Pairs
  | [],ss => ([],some ss)
  | (i,x)::rest,ss =>
    if h : paired i rest then
      let y := rest.head (by intro e; simp [paired,e] at h)
      push (i/2,x,y.2) (plan rest.tail ss)
    else
      match ss with
      | [] => ([],none)
      | d::ds =>
        let p := if i % 2 = 0 then (i/2,x,d) else (i/2,d,x)
        push p (plan rest ds)
termination_by xs _ => xs.length
decreasing_by all_goals simp

def complete (r : Pairs) := r.2.map fun ss => (r.1,ss)

theorem push_complete (p : Pair Digest) (r : Pairs) :
    complete (push p r) = emit p (complete r) := by
  rcases r with ⟨_,_|_⟩ <;> rfl

theorem plan_eq (xs : List (Node Digest)) (ss : List Digest) :
    complete (plan xs ss) = layer xs ss := by
  induction xs,ss using plan.induct with
  | case1 => rw [plan,layer]; rfl
  | case2 i x rest ss hp ih =>
    rw [plan.eq_def,layer.eq_def]
    simp only [hp,↓reduceDIte,push_complete,ih]
  | case3 i x rest hp =>
    rw [plan.eq_def,layer.eq_def]
    simp only [hp,↓reduceDIte]; rfl
  | case4 i x rest hp d ds ih =>
    rw [plan.eq_def,layer.eq_def]
    simp only [hp,↓reduceDIte,push_complete,ih]

theorem length_plan (xs : List (Node Digest)) (ss : List Digest) :
    (plan xs ss).1.length ≤ xs.length := by
  induction xs,ss using plan.induct with
  | case1 => simp [plan]
  | case2 i x rest ss hp ih =>
    rw [plan.eq_def]
    simp only [hp,↓reduceDIte,push,List.length_cons]
    rw [List.length_tail] at ih
    omega
  | case3 i x rest hp => rw [plan.eq_def]; simp [hp]
  | case4 i x rest hp d ds ih =>
    rw [plan.eq_def]
    simp only [hp,↓reduceDIte]
    exact Nat.succ_le_succ ih

variable {A : Type} (fmt : Layout A) {g : Context}

def parent (p : Pair Digest) : Game (Node Digest) :=
  Front.chain (fun d => .done (p.1,d)) (compression (fmt.iv,p.2,0,64,4))

def hash (f : Channel.Table) (x y : Digest) := (f (fmt.iv,(x,y),0,64,4)).1

theorem parent_cost (p : Pair Digest) : (parent fmt p).within 1 := fun _ => trivial

theorem parent_replay (p : Pair Digest) :
    Certifies g (parent fmt p) (Drift.Frontier.merge (hash fmt g.table) p)
      (Verifier.Authentication.Recorded fmt (Online.raw g.ideal) (hash fmt g.table) p) := by
  apply (asked (fmt.iv,p.2,0,64,4) (g := g) (by change (4 : BitVec 32).toNat ≤ 4; decide)).chain
  intro hit
  exact pure _ hit

def levels : ℕ → List (Node Digest) → List Digest → Game (Option Digest)
  | 0,[(0,d)],[] => .done (some d)
  | 0,_,_ => .done none
  | n+1,xs,ss =>
    let r := plan xs ss
    Front.chain (fun ys => match r.2 with
      | none => .done none
      | some tail => levels n ys tail) (each (parent fmt) r.1)

theorem each_then_cost {I X Y : Type} {k q : ℕ} {f : I → Game X}
    (cost : ∀ i, (f i).within k) (ps : List I) (go : List X → Game Y)
    (cap : ∀ ys, ys.length = ps.length → (go ys).within q) :
    (Front.chain go (each f ps)).within (ps.length*k + q) := by
  induction ps generalizing go with
  | nil => simpa [each,Front.chain] using cap [] rfl
  | cons p ps ind =>
    rw [each,List.length_cons,Nat.succ_mul,Nat.add_comm (ps.length*k),Nat.add_assoc]
    have bind {U V W : Type} (g : Game U) (a : U → Game V) (b : V → Game W) :
        Front.chain b (Front.chain a g) = Front.chain (fun x => Front.chain b (a x)) g := by
      induction g with
      | done => rfl
      | ask i next rec => simp only [Front.chain]; congr; funext x; exact rec x
    rw [bind]
    apply Front.chain_cost (cost p)
    intro y
    rw [bind]
    exact ind _ fun ys len => cap (y::ys) (by simp [len])

theorem levels_cost (n : ℕ) (xs : List (Node Digest)) (ss : List Digest) :
    (levels fmt n xs ss).within (n * xs.length) := by
  induction n generalizing xs ss with
  | zero => rw [levels.eq_def]; split <;> trivial
  | succ n ih =>
    rw [levels.eq_def,Nat.succ_mul,Nat.add_comm (n*xs.length)]
    dsimp only
    have le := length_plan xs ss
    apply Squeeze.weaken (m := xs.length + n*xs.length) _ (Nat.add_le_add_right le _)
    rw [← Nat.mul_one (plan xs ss).1.length]
    refine each_then_cost (parent_cost fmt) _ _ ?_
    intro ys len
    split
    · trivial
    · exact Squeeze.weaken (ih _ _) (Nat.mul_le_mul_left n (len.trans_le le))

theorem levels_run {n : ℕ} {xs : List (Node Digest)} {ss : List Digest} {d : Digest} {m l : RawLog}
    (ok : Sampling.Consistent g.table m)
    (run : Drift.Table.play g.table (Raw.program (levels fmt n xs ss)) m = (l,some d))
    (cut : l <+: g.raw) :
    root (hash fmt g.table) n xs ss = some d ∧
      Verifier.Authentication.Logged fmt (Online.raw g.ideal) (hash fmt g.table) n xs ss := by
  induction n generalizing m xs ss with
  | zero =>
    rw [levels.eq_def] at run
    split at run
    · exact ⟨by rw [root.eq_def]; exact congrArg Prod.snd run,trivial⟩
    · cases (show (none : Option Digest) = some d from congrArg Prod.snd run)
    · contradiction
  | succ n ih =>
    dsimp only [levels] at run
    rw [Front.chain_play] at run
    let ps := (plan xs ss).1
    obtain ⟨u,ys,e⟩ : ∃ u ys, Drift.Table.play g.table (Raw.program (each (parent fmt) ps)) m = (u,ys) :=
      ⟨_,_,rfl⟩
    unfold ps at e
    rw [e] at run
    dsimp only at run
    split at run
    · cases (show (none : Option Digest) = some d from congrArg Prod.snd run)
    rename_i tail pass
    have pre := extends_log g.table (Raw.program (levels fmt n ys tail)) u
    rw [run] at pre
    obtain ⟨rfl,logged⟩ := each_replay (parent_replay fmt (g := g)) ps ok e (pre.trans cut)
    obtain ⟨rest,more⟩ := ih (g.consistent.before (pre.trans cut)) run
    have exactLayer : layer xs ss = some (ps,tail) := by rw [← plan_eq,complete,pass]; rfl
    constructor
    · rw [root.eq_def]; dsimp only; rw [exactLayer]; exact rest
    · rw [Verifier.Authentication.Logged]
      intro pairs rem hit
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hit.symm.trans exactLayer))
      exact ⟨logged,more⟩

end Ironwood.Boundary.Simulator.Flow.Tree
