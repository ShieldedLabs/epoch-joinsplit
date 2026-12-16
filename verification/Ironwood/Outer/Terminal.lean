module
public import Ironwood.Outer.Reconstruct
public import Ironwood.Outer.LinkHonest
public import Ironwood.Outer.Sampling
public import Ironwood.Outer.Join
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Reconstruct first, then sample eleven distinct positions. A malformed
or singular system rejects without issuing a query. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer.Terminal
open DriftLab Binary Folding Link Finset
open scoped Classical BigOperators

-- Keep the sum instance for terminal and external queries, including
-- the full compression-family identifier of each terminal trial.
set_option synthInstance.maxSize 2048

abbrev Request (F : Type) := Exit F × Tail F × Trial
abbrev Draw := Sample Third.schedule.Position Third.schedule.queries
abbrev Coins (F : Type) (_ : Request F) := Reservation Third.schedule.Position Third.schedule.queries
abbrev Message (F : Type) := Tail F × Trial
abbrev View₃ (F : Type) [Field F] := View F Third.schedule.Position 7 5
abbrev Decoder (F : Type) := (Third.schedule.Position → Option F) → Option (Cube 7 F)

instance : Nonempty (Fin Third.schedule.queries ↪ Third.schedule.Position) :=
  ⟨Fin.castLEEmb (by decide)⟩

variable {F D : Type} [Field F] [Fintype F] (O : D → Type)
    (v : View₃ F) (decode : Decoder F)

def accept (x : Exit F) (h : Column F) (c : Draw) :=
  c.1 = 0 ∧ Disclosure.passes v x h c.2

def ask (x : Exit F) (t : Tail F) (i : Trial) : Algo (Join (Coins F) O) Draw :=
  .query (.inl (x,t,i)) fun c => .done (reveal c)

def finish : Reduction (pinnedBoundary (s := Third.shape) (R := Join (Coins F) O) v 0)
    (.output id) (Message F) where
  reduce x m :=
    match reconstruct x m.1 with
    | none => .done False
    | some h => (ask O x m.1 m.2).bind fun c => .done (accept v x h c)
  prove x h :=
    let t := (split h).2
    if regular x then
      (Link.search (ask O x t) Link.trials).bind fun i => .done ((t,i),())
    else .done ((t,default),())
  extract _ x m _ := (reconstruct x m.1).bind (recover v decode x)

def rate : Request F ⊕ D → ℝ
  | .inl _ => 1 / q F
  | .inr _ => 0

def loss : Entry (Join (Coins F) O) → ℝ
  | ⟨.inl (x,t,_),c⟩ =>
    if c.1 = 0 then Disclosure.loss v decode x (reconstruct x t) c.2.1 else 0
  | ⟨.inr _,_⟩ => 0

theorem sound [DecidableEq D] [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
    (dec : Corrects (s := Third.shape) v decode (v.cutoff+1))
    (price : Disclosure.Price (Fintype.card Third.schedule.Position) v.cutoff v.width
      Third.schedule.queries (q F)) :
    Accounted (finish O v decode) (Log.weightedCount rate) := by
  have nn (e : Entry (Join (Coins F) O)) : 0 ≤ loss O v decode e := by
    rcases e with ⟨⟨x,t,i⟩ | d,c⟩
    · simp only [loss]
      split
      · exact Disclosure.nonneg ..
      · exact le_rfl
    · exact le_rfl
  have pos (l : Log (Join (Coins F) O)) : ∀ r ∈ l.map (loss O v decode), 0 ≤ r := by
    simpa using fun e (_ : e ∈ l) => nn e
  refine ⟨⟨fun l => (l.map (loss O v decode)).sum,rfl,fun l => List.sum_nonneg (pos l),?_⟩,?_⟩
  · intro l _ k _
    have avg : (𝔼 c, loss O v decode ⟨k,c⟩) ≤ rate k := by
      rcases k with ⟨x,t,i⟩ | d
      · exact reveal_bound (p := 1 / q F) (I := Third.schedule.Position) (j := Third.schedule.queries)
          (fun c => if c.1 = 0 then Disclosure.loss v decode x (reconstruct x t) c.2 else 0)
          (Disclosure.average (s := Third.shape) (j := Third.schedule.queries) v decode x (reconstruct x t) dec le_rfl price)
      · simp [loss,rate]
    simp [Log.weightedCount,expect_sub_distrib,expect_add_distrib]
    linarith
  intro l x m y run w
  change Exit F at x
  specialize pos l
  have base : 0 ≤ (pinnedBoundary (s := Third.shape) v 0).potential l x
      (w.bind ((finish O v decode).extract l x m)) := by
    simp only [pinnedBoundary]
    split
    · exact zero_le_one
    · exact best_nonneg ..
  by_cases win : ∃ u, w = some u ∧ id y
  · obtain ⟨u,rfl,hy⟩ := win
    change y at hy
    cases found : reconstruct x m.1 with
    | none =>
      simp only [finish,found,Algo.replay,Option.some.injEq] at run
      exact False.elim (run.symm ▸ hy)
    | some h =>
      simp only [finish,found,ask,Algo.replay_bind,Algo.replay] at run
      obtain ⟨c,hc,eq⟩ := Option.bind_eq_some_iff.mp run
      cases eq
      obtain ⟨c,raw,eq⟩ := Option.bind_eq_some_iff.mp hc
      cases eq
      obtain ⟨tag,pass⟩ := hy
      have bound := List.single_le_sum pos _ (List.mem_map.mpr
        ⟨_,Log.mem_of_lookup raw,rfl⟩)
      change Reservation Third.schedule.Position Third.schedule.queries at c
      have tag' : c.1 = 0 := tag
      simp only [loss,tag',ite_true,found] at bound
      apply le_trans _ bound
      simp only [Boundary.output,Boundary.input,finish,pinnedBoundary,found,
        Option.bind_some,id_eq,accept,tag,pass,and_self]
      exact Disclosure.covers v decode x h c.2.1 pass
  · apply le_trans _ (List.sum_nonneg pos)
    exact sub_nonpos.mpr ((ite_eq_right win).le.trans base)

/-- With a full word and passing fold tags, the verifier accepts exactly
when the terminal nonce succeeds. The nonce may have exhausted its range. -/
theorem honest [DecidableEq D] {l : Log (Join (Coins F) O)} (x : Exit F) (h : Column F) {m : Message F}
    {original : Table F 7 5} (inv : Wire.valid v original x h)
    (full : ∀ i, v.matchesAt .start original i) (ok : x.ok) (reg : regular x)
    (run : ((finish O v decode).prove x h).replay l = some (m,())) :
    m.1 = (split h).2 ∧ ∃ c, (ask O x m.1 m.2).replay l = some c ∧
      ((finish O v decode).reduce x m).replay l = some (c.1 = 0) := by
  simp only [finish,ite_eq_left reg,Algo.replay_bind,Option.bind_eq_some_iff,
    Algo.replay,Option.some.injEq] at run
  obtain ⟨i,search,eq⟩ := run
  cases eq
  obtain ⟨c,hc⟩ := Link.search_replay _ _ search
  refine ⟨rfl,c,hc,?_⟩
  have eqs := inv.1.2.2 ok
  have sol := (reconstruct_iff x (split h).2 h).mpr ⟨reg,rfl,eqs.2.2⟩
  have pass : Disclosure.passes v x h c.2 := by
    refine ⟨eqs,fun j => ?_⟩
    rw [← inv.1.2.1]
    exact (mem_filter.mp (v.support_path x.path original
      (mem_filter.mpr ⟨mem_univ _,full (c.2 j)⟩))).2
  simp only [finish,sol,Algo.replay_bind,hc,Option.bind_some,Algo.replay,accept,pass,and_true]

end Ironwood.Outer.Terminal
