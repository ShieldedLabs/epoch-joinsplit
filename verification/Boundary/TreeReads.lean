import Ironwood.Online.Backward
import Boundary.Index

/-! Reconstruct all positions together. The only input from the history
is one reverse lookup at a time. Missing or malformed nodes erase their
entire subtree. The path specification remains convenient for soundness. -/
noncomputable section
namespace Ironwood.Boundary.Index
open Commitment Outer

inductive Plan (α : Type) where
  | done (value : α)
  | ask (d : Security.Digest) (next : Option Security.Key → Plan α)

namespace Plan
variable {α β : Type}

def run (t : Tables) : Plan α → α
  | .done x => x
  | .ask d k => run t (k (t.producer d))

def reads (t : Tables) : Plan α → ℕ
  | .done _ => 0
  | .ask d k => 1 + reads t (k (t.producer d))

def within (n : ℕ) : Plan α → Prop
  | .done _ => True
  | .ask _ k => 0 < n ∧ ∀ a, within (n-1) (k a)

def bind (f : α → Plan β) : Plan α → Plan β
  | .done x => f x
  | .ask d k => .ask d fun a => bind f (k a)

theorem run_bind (t : Tables) (p : Plan α) (f : α → Plan β) :
    (p.bind f).run t = (f (p.run t)).run t := by
  induction p with
  | done => rfl
  | ask d k ih => exact ih _

theorem reads_le {p : Plan α} {n : ℕ} (h : p.within n) (t : Tables) : p.reads t ≤ n := by
  induction p generalizing n with
  | done => exact Nat.zero_le _
  | ask d k ih =>
    rw [within] at h
    rw [reads]
    have := ih _ (h.2 (t.producer d))
    have := h.1
    omega

theorem mono {n m : ℕ} {p : Plan α} (hp : p.within n) (h : n ≤ m) : p.within m := by
  induction p generalizing n m with
  | done => trivial
  | ask d k ih =>
    rw [within] at hp ⊢
    exact ⟨hp.1.trans_le h,fun a => ih a (hp.2 a) (Nat.sub_le_sub_right h _)⟩

theorem within_bind {n m : ℕ} {p : Plan α} {f : α → Plan β}
    (hp : p.within n) (hf : ∀ a, (f a).within m) : (p.bind f).within (n+m) := by
  induction p generalizing n with
  | done x => exact mono (hf x) (Nat.le_add_left ..)
  | ask d k ih =>
    rw [within] at hp
    rw [bind,within]
    have := hp.1
    refine ⟨by omega,fun a => ?_⟩
    rw [show n+m-1 = n-1+m by omega]
    exact ih a (hp.2 a)

variable (t : Tables)

def measure : Plan α → α × ℕ
  | .done x => (x,0)
  | .ask d f =>
    let (x,n) := measure (f (t.producer d))
    (x,1+n)

theorem measure_eq (p : Plan α) : measure t p = (p.run t,p.reads t) := by
  induction p with
  | done => rfl
  | ask d f ih => simp only [measure,ih,run,reads]
end Plan

variable {α : Type} (s : Layout α)
open DriftLab.FiatShamir.Blake3

def blocks (base : ℕ) : (n : ℕ) → Bool → Digest → Plan (Option (Fin n → Block))
  | 0, _, d => .done (if d = s.iv then some Fin.elim0 else none)
  | n+1, last, d => .ask d fun
    | none => .done none
    | some (cv,b,ctr,len,tag) =>
      if ctr = s.counter base ∧ len = 64 ∧ tag = Leaf.flags n last then
        (blocks base n false cv).bind fun prev => .done (prev.map fun bs => Fin.snoc bs b)
      else .done none

theorem blocks_bound (base n : ℕ) (last : Bool) (d : Digest) :
    (blocks s base n last d).within n := by
  induction n generalizing last d with
  | zero => trivial
  | succ n ih =>
    rw [blocks,Plan.within]
    refine ⟨by omega,?_⟩
    rintro (_|⟨cv,b,ctr,len,tag⟩)
    · trivial
    dsimp only
    split
    · exact Plan.within_bind (m := 0) (ih false cv) fun _ => trivial
    · trivial

theorem blocks_eq (l : Security.History) (base n : ℕ) (last : Bool) (d : Digest) :
    (blocks s base n last d).run (build l) =
      Blocks.read Leaf.flags s.iv (s.counter base) (Raw.treeCalls l) n last d := by
  induction n generalizing last d with
  | zero => rfl
  | succ n ih =>
    rw [blocks,Plan.run,producer,Blocks.read]
    cases Commitment.producer (Raw.treeCalls l) d with
    | none => rfl
    | some e =>
      rcases e with ⟨cv,b,ctr,len,tag⟩
      dsimp only
      split
      · rename_i h
        rw [Plan.run_bind,ih]
        simp [Plan.run,guard,h,Option.map_eq_bind]
      · rename_i h
        simp [Plan.run,guard]
        split <;> [contradiction; rfl]

abbrev Chunk (α : Type) := ℕ → Option α

def fill : ℕ → Digest → ℕ → Plan (Chunk α)
  | 0, d, base =>
    (blocks s base s.blocks true d).bind fun bs =>
      let v := bs.map s.pack.symm
      .done fun i => if i = base then v else none
  | n+1, d, base => .ask d fun
    | none => .done fun _ => none
    | some (cv,(a,b),ctr,len,tag) =>
      if cv = s.iv ∧ ctr = 0 ∧ len = 64 ∧ tag = 4 then
        let mid := base + 2^n
        (fill n a base).bind fun left =>
        (fill n b mid).bind fun right =>
        .done fun i => if i < mid then left i else right i
      else .done fun _ => none

theorem fill_eq (l : Security.History) (n : ℕ) (d : Digest) (base i : ℕ) :
    (fill s n d base).run (build l) i = Commitment.extract s (Raw.treeCalls l) n d base i := by
  induction n generalizing d base with
  | zero =>
    rw [fill,Plan.run_bind,blocks_eq,Commitment.extract]
    rfl
  | succ n ih =>
    rw [fill,Plan.run,producer,Commitment.extract]
    cases Commitment.producer (Raw.treeCalls l) d with
    | none => rfl
    | some e =>
      rcases e with ⟨cv,⟨a,b⟩,ctr,len,tag⟩
      dsimp only
      split
      · rename_i h
        simp [Plan.run_bind,Plan.run,ih,guard,h]
      · rename_i h
        simp [Plan.run,guard]
        split <;> [contradiction; rfl]

def probes (n : ℕ) := (s.blocks + 1) * 2^n - 1

theorem fill_bound (n : ℕ) (d : Digest) (base : ℕ) :
    (fill s n d base).within (probes s n) := by
  induction n generalizing d base with
  | zero =>
    rw [fill,probes,pow_zero,mul_one,Nat.add_sub_cancel]
    exact Plan.within_bind (m := 0) (blocks_bound ..) fun _ => trivial
  | succ n ih =>
    have pos : 0 < (s.blocks + 1) * 2^n := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))
    have step : probes s (n+1) = probes s n + probes s n + 1 := by
      simp only [probes,pow_succ,← mul_assoc]
      omega
    rw [step,fill,Plan.within]
    refine ⟨by omega,?_⟩
    rintro (_|⟨cv,⟨a,b⟩,ctr,len,tag⟩)
    · trivial
    dsimp only
    split
    · exact Plan.within_bind (ih a base) fun _ =>
        Plan.within_bind (m := 0) (ih b _) fun _ => trivial
    · trivial

def trees (z : Online.Exits) : Plan Online.Trees :=
  (fill LaneCodec.first First.logN z.a 0).bind fun a =>
  (fill LaneCodec.second Second.logN z.b 0).bind fun b =>
  (fill LaneCodec.third Third.logN z.c 0).bind fun c =>
  .done ⟨fun i => a i.val,fun i => b i.val,fun i => c i.val⟩

theorem trees_eq (l : Security.History) (z : Online.Exits) :
    (trees z).run (build l) = z.trees (Raw.treeCalls l) := by
  simp only [trees,Plan.run_bind,Plan.run,Online.Exits.trees,fill_eq]
  rfl

theorem trees_bound (z : Online.Exits) : (trees z).within 7733245 := by
  unfold trees
  change Plan.within (probes LaneCodec.first First.logN +
    (probes LaneCodec.second Second.logN + (probes LaneCodec.third Third.logN + 0))) _
  apply Plan.within_bind (fill_bound ..)
  intro a
  apply Plan.within_bind (fill_bound ..)
  intro b
  apply Plan.within_bind (fill_bound ..)
  exact fun _ => trivial

end Ironwood.Boundary.Index
