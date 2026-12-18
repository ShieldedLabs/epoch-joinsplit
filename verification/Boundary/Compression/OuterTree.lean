import Boundary.Compression.RawChain
import Ironwood.Verifier.Authentication

/-! Merkle replay uses the very same first-answer log as the channel.
Every prefix of an executed game can be certified against the final log,
including repeated leaf blocks and parents shared with other openings. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Tree
open Drift Security Speculation
open Ironwood.Commitment (Layout compress treeLog)
open scoped Classical
set_option maxHeartbeats 740000
set_option maxRecDepth 5200

variable {X Y I : Type} {g : Context}

private theorem filtered (h : RawLog) (k : Key) (flag : k.2.2.2.2.toNat ≤ 4) :
    Log.lookup (treeLog h) k = h.lookup k := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    by_cases eq : e.input = k
    · simp [treeLog,Commitment.isTree,eq,flag,Log.lookup]
    · simp only [treeLog,List.filter_cons]
      unfold treeLog Log.lookup at ih
      split <;> simpa [Log.lookup,eq] using ih

theorem unchanged (g : Context) (k : Key) (flag : k.2.2.2.2.toNat ≤ 4) :
    (Online.raw g.ideal).lookup k = g.raw.lookup k := by
  obtain ⟨c,walk⟩ := g.walk
  rw [← filtered _ _ flag,Walk.tree (plan := schedule g.domain (select g.start)) walk,
    filtered _ _ flag]

def Certifies (g : Context) (p : Game X) (x : X) (fact : Prop) :=
  ∀ ⦃m l : RawLog⦄ ⦃y : X⦄, Sampling.Consistent g.table m →
    Drift.Table.play g.table (Raw.program p) m = (l,y) → l <+: g.raw → y = x ∧ fact

variable {p : Game X} {x : X} {P Q : Prop}

theorem pure (x : X) (h : P) : Certifies g (.done x) x P := by
  intro m l y _ run _
  exact ⟨(congrArg Prod.snd run).symm,h⟩

theorem Certifies.chain {next : X → Game Y} {y : Y}
    (first : Certifies g p x P) (thenDo : P → Certifies g (next x) y Q) :
    Certifies g (Front.chain next p) y Q := by
  intro m l z ok run cut
  rw [Front.chain_play] at run
  obtain ⟨u,v,e⟩ : ∃ u v, Drift.Table.play g.table (Raw.program p) m = (u,v) :=
    ⟨_,_,rfl⟩
  rw [e] at run
  change Drift.Table.play g.table (Raw.program (next v)) u = _ at run
  have pre := extends_log g.table (Raw.program (next v)) u
  rw [run] at pre
  obtain ⟨rfl,h⟩ := first ok e (pre.trans cut)
  exact thenDo h (g.consistent.before (pre.trans cut)) run cut

def compression (k : Key) : Game Digest := .ask k fun y => .done y.1

theorem asked (k : Key) (flag : k.2.2.2.2.toNat ≤ 4) :
    Certifies g (compression k) (g.table k).1
      ((compress k).replay (Online.raw g.ideal) = some (g.table k).1) := by
  intro m l y ok run cut
  rw [compression,Sampling.ask _ _ _ _ ok] at run
  change (Sampling.record g.table m k,(g.table k).1) = (l,y) at run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj run
  have hit := Channel.logged g.table ok (cs := [k]) (k := k) List.mem_cons_self
  obtain ⟨t,rfl'⟩ := cut
  refine ⟨rfl,?_⟩
  rw [compress,Algo.replay,unchanged _ k flag,← rfl',Log.lookup_append]
  change (Sampling.record g.table m k).lookup k = _ at hit
  rw [hit]
  rfl

variable (iv : Digest) (counter : BitVec 64)

def blocks : (n : ℕ) → Bool → (Fin n → Chunk) → Game Digest
  | 0,_,_ => .done iv
  | n+1,last,v => Front.chain (fun cv =>
      compression (cv,v (Fin.last n),counter,64,Commitment.Leaf.flags n last)) (blocks n false (Fin.init v))

def fold (f : Channel.Table) : (n : ℕ) → Bool → (Fin n → Chunk) → Digest
  | 0,_,_ => iv
  | n+1,last,v =>
    let cv := fold f n false (Fin.init v)
    (f (cv,v (Fin.last n),counter,64,Commitment.Leaf.flags n last)).1

theorem blocks_cost (n : ℕ) (last : Bool) (v : Fin n → Chunk) :
    (blocks iv counter n last v).within n := by
  induction n generalizing last with
  | zero => trivial
  | succ n ih =>
    rw [blocks]
    exact Front.chain_cost (ih _ _) (fun _ _ => trivial)

theorem blocks_replay (n : ℕ) (last : Bool) (v : Fin n → Chunk) :
    let d := fold iv counter g.table n last v
    Certifies g (blocks iv counter n last v) d
      ((Commitment.Blocks.hash Commitment.Leaf.flags iv counter n last v).replay (Online.raw g.ideal) = some d) := by
  induction n generalizing last with
  | zero => exact pure _ rfl
  | succ n ih =>
    rw [blocks,fold]
    apply Certifies.chain (ih false (Fin.init v))
    intro prev
    rw [Commitment.Blocks.hash,Algo.replay_bind,prev,Option.bind_some]
    apply asked
    change (Commitment.Leaf.flags n last).toNat ≤ 4
    unfold Commitment.Leaf.flags
    split_ifs <;> decide

def each (call : I → Game X) : List I → Game (List X)
  | [] => .done []
  | i::is => Front.chain (fun y => Front.chain (fun ys => .done (y::ys)) (each call is)) (call i)

theorem each_cost {call : I → Game X} {n : ℕ} (cost : ∀ i, (call i).within n) (is : List I) :
    (each call is).within (is.length*n) := by
  induction is with
  | nil => trivial
  | cons i is ih =>
    rw [each,List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply Front.chain_cost (cost i)
    intro y
    simpa only [Nat.add_zero] using
      (Front.chain_cost (k := fun ys => .done (y::ys)) (q := 0) ih (fun _ => trivial))

theorem each_replay {call : I → Game X} {value : I → X} {fact : I → Prop}
    (cert : ∀ i, Certifies g (call i) (value i) (fact i)) (is : List I) :
    Certifies g (each call is) (is.map value) (∀ i ∈ is, fact i) := by
  induction is with
  | nil => exact pure [] (by simp)
  | cons i is ih =>
    rw [each]
    apply Certifies.chain (cert i)
    intro here
    apply Certifies.chain ih
    intro tail
    exact pure _ (by simp [here]; exact tail)

end Ironwood.Boundary.Simulator.Flow.Tree
