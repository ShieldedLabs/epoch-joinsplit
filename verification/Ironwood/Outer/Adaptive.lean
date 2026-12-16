module

public import Ironwood.Outer.Oracle
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity

/-! Adaptive queries for one fold. `drift` bounds the expected growth
of the allowance. `covers` bounds every recorded continuation pointwise.
The log may contain attempts from before the point draw. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer
open DriftLab Binary Folding Finset
open scoped Classical BigOperators

/- The parent/child account argument follows DriftLab's FourAdaptive.
   Separating the levels lets each fold export its own Sound theorem. -/
variable {F I D : Type} [Field F] {s : Shape} {n : ℕ}
  (O : D → Type)
  [Fintype I] [Fintype F] (v : View F I s.m s.depth) (b : Budget s v)

abbrev Label (F : Type) (s : Shape) (n : ℕ) := Reply F s n × Nonce s

def root : Key F s D → Key F s D
  | .close x a id _ _ _ => .probes x a id
  | i => i

def level : Key F s D → Option ℕ
  | .probes (n := n) .. | .close (n := n) .. => some n
  | _ => none

omit [Field F] [Fintype F] in
theorem level_root (i : Key F s D) : level (root i) = level i := by cases i <;> rfl

def good (x : State F s (n+1)) :=
  ¬ b.bad (fun i => (x.pins i).point)

def table (l : Log (Answer F s O)) (x : State F s (n+1)) (a : Packet F s) (id : Wire.ProbeId)
    (p : Points F s n) (k : Label F s n) : Option (Coins F s n) :=
  l.lookup (.close x a id p k.1 k.2)

def gainAt (x : State F s (n+1)) (a : Packet F s)
    (p : Points F s n) (k : Label F s n) (c : Coins F s n) :=
  increase v x a p k.1 c

/-- Each probe and all its possible closes have one account. An ambiguous
entry is charged once at the entry key, so its probes need no account. -/
def account (l : Log (Answer F s O)) : Key F s D → ℝ
  | .probes x a id => if good v b x then
      Probe.value (gainAt v x a) (q F) (l.lookup (.probes x a id)) (table O l x a id) else 0
  | _ => 0

theorem best_le (x : State F s n) : x.best v ≤ 1 := by
  apply sup'_le
  intro h _
  split
  · exact min_le_left _ _
  · exact zero_le_one

theorem nonneg (l : Log (Answer F s O)) (i : Key F s D) : 0 ≤ account O v b l i := by
  cases i with
  | probes =>
    simp only [account]
    split
    · exact Probe.positive _ _ (qpos F) (fun _ _ _ => le_max_left ..) _ _
    · exact le_rfl
  | _ => exact le_rfl

private theorem stable (l : Log (Answer F s O)) (i : Key F s D) (a : Answer F s O i) (j : Key F s D)
    (ne : root i ≠ j) : account O v b (l ++ [⟨i,a⟩]) j = account O v b l j := by
  cases j with
  | probes x m id =>
    have neq : i ≠ .probes x m id := fun eq => ne (congrArg root eq)
    have eq : table O (l ++ [⟨i,a⟩]) x m id = table O l x m id := by
      funext p k
      exact Adaptive.other l a (show i ≠ .close x m id p k.1 k.2 from fun h => ne (h ▸ rfl))
    simp only [account,eq,Adaptive.other l a neq]
  | _ => rfl

/-- Opening a previously unknown probe changes its account even if the
prover already asked about some of the possible closing challenges. -/
private theorem probe_update (l : Log (Answer F s O)) (x : State F s (n+1)) (a : Packet F s) (id : Wire.ProbeId)
    (miss : l.lookup (.probes x a id) = none) :
    (𝔼 p : Points F s n, account O v b (l ++ [⟨.probes x a id,p⟩]) (.probes x a id)) ≤
      account O v b l (.probes x a id) + 1 / q F := by
  have eq (p : Answer F s O (.probes x a id)) : table O (l ++ [⟨.probes x a id,p⟩]) x a id = table O l x a id := by
    funext u k
    exact Adaptive.other l p (show Key.probes x a id ≠ .close x a id u k.1 k.2 by intro h; cases h)
  by_cases ok : good v b x
  · simp only [account,ok,ite_true,eq,Adaptive.same l _ _ miss,miss]
    exact Probe.parent _ _ (qpos F) _ (b.probes x a ok)
  · have := qpos F
    simp only [account,ite_eq_right ok,expect_const univ_nonempty]
    positivity

/-- A new nonce reveals exactly one cell in the table of possible closes.
DriftLab's child inequality applies before or after learning the points. -/
private theorem close_update (l : Log (Answer F s O)) (x : State F s (n+1)) (a : Packet F s) (id : Wire.ProbeId)
    (p : Points F s n) (e : Reply F s n) (i : Nonce s)
    (miss : l.lookup (.close x a id p e i) = none) :
    (𝔼 c : Coins F s n, account O v b (l ++ [⟨.close x a id p e i,c⟩]) (.probes x a id)) ≤
      account O v b l (.probes x a id) + 1 / q F := by
  have : Nonempty (Coins F s n) := by cases n <;> simp only [Coins, Weights] <;> infer_instance
  have eq (c : Answer F s O (.close x a id p e i)) :
      (l ++ [⟨.close x a id p e i,c⟩] : Log (Answer F s O)).lookup (.probes x a id) =
      l.lookup (.probes x a id) :=
    Adaptive.other l c (by intro h; cases h)
  by_cases ok : good v b x
  · simp only [account,ok,ite_true]
    simp only [eq]
    let next (c : Coins F s n) := table O (l ++ [⟨.close x a id p e i,c⟩]) x a id
    have before : table O l x a id p (e,i) = none := miss
    have hit (c) : next c p (e,i) = some c := Adaptive.same l (.close x a id p e i) c miss
    have same (c u k) (ne : (u,k) ≠ (p,(e,i))) : next c u k = table O l x a id u k := by
      rcases k with ⟨v,b⟩
      exact Adaptive.other l (i := .close x a id p e i) (j := .close x a id u v b) c
        (by intro h; cases h; exact ne rfl)
    have le (c) : gainAt v x a p (e,i) c ≤ 1 :=
      max_le zero_le_one ((sub_le_self _ (best_nonneg _ _)).trans (best_le _ _))
    exact Probe.child (gainAt v x a) (q F) (qpos F) (l.lookup (.probes x a id))
      (table O l x a id) p (e,i) next before hit same (b.size n x.path.remaining) le
  · have := qpos F
    simp only [account,ite_eq_right ok,expect_const univ_nonempty]
    positivity

section
variable [∀ d, Fintype (O d)]

private theorem update (l : Log (Answer F s O)) (i : Key F s D) (miss : l.lookup i = none) :
    (𝔼 a : Answer F s O i, account O v b (l ++ [⟨i,a⟩]) (root i)) ≤
      account O v b l (root i) + 1 / q F := by
  cases i with
  | outside | entry =>
    have := qpos F
    simp [root,account]
  | probes x a id => exact probe_update O v b l x a id miss
  | close x a id p e i => exact close_update O v b l x a id p e i miss

/-- A level owns both keys for its fold, even when a close is asked first. -/
def fee (n : ℕ) (i : Key F s D) : ℝ := if level i = some n then 1 / q F else 0

def ledger (n : ℕ) (l : Log (Answer F s O)) (i : Key F s D) :=
  if level i = some n then account O v b l i else 0

variable [∀ d, Nonempty (O d)]

theorem drift (n : ℕ) :
    HasDrift (Adaptive.total root (ledger O v b n)) (Log.weightedCount (fee n)) := by
  apply Adaptive.drift
  · intro i
    cases i <;> simp [ledger,level,account,Log.lookup]
    intros
    exact Probe.empty ..
  · intro l i a j ne
    simp only [ledger,stable O v b l i a j ne]
  · intro l i miss
    by_cases h : level i = some n
    · simp only [ledger,fee,level_root,h,ite_true]
      exact update O v b l i miss
    · simp [ledger,fee,level_root,h]

end

private theorem ledger_nonneg (n : ℕ) (l : Log (Answer F s O)) (j : Key F s D) :
    0 ≤ ledger O v b n l j := by
  unfold ledger
  split
  · exact nonneg O v b l j
  · exact le_rfl

theorem allowance_nonneg (n : ℕ) (l : Log (Answer F s O)) :
    0 ≤ Adaptive.total root (ledger O v b n) l :=
  sum_nonneg fun j _ => ledger_nonneg O v b n l j

/-- The same allowance covers every replayable pair of answers,
regardless of which nonce the prover eventually submits. -/
theorem covers (l : Log (Answer F s O)) (x : State F s (n+1)) (a : Packet F s) (id : Wire.ProbeId)
    (p : Points F s n) (e : Reply F s n) (i : Nonce s) (c : Coins F s n)
    (hp : l.lookup (.probes x a id) = some p) (hc : l.lookup (.close x a id p e i) = some c)
    (w : Option (Table F s.m s.depth)) :
    (guarded O v b.bad n).potential l (advance x a p e c) w -
      (guarded O v b.bad (n+1)).potential l x w ≤ Adaptive.total root (ledger O v b n) l := by
  have mem : Key.probes x a id ∈ Adaptive.active root l := Adaptive.mem root hp
  apply le_trans _ (single_le_sum (fun j _ => ledger_nonneg O v b n l j) mem)
  simp only [guarded,pinnedBoundary,ledger,level,ite_true]
  have pins : (advance x a p e c).pins = x.pins := rfl
  have same : (advance x a p e c).pinned v = x.pinned v := rfl
  simp only [pins,same]
  by_cases ok : good v b x
  · have le : gainAt v x a p (e,i) c ≤ account O v b l (.probes x a id) := by
      simp only [account,ok,ite_true,hp]
      exact Probe.covers (gainAt v x a) _ (qpos F) (fun _ _ _ => le_max_left ..)
        p (e,i) (table O l x a id) hc
    unfold good at ok
    rw [ite_eq_right ok, ite_eq_right ok]
    split
    · rw [sub_self]
      exact nonneg O v b l _
    · exact (le_max_right _ _).trans le
  · unfold good at ok
    simp only [ite_eq_left (not_not.mp ok),sub_self]
    exact nonneg O v b l _

end Ironwood.Outer
