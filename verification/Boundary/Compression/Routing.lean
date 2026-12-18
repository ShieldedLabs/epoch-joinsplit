import Boundary.Compression.EntryRule
import Boundary.Compression.EntryPath
import Ironwood.Commitment.TreeLog

/-! Every update is confined to a previously untouched family. The
ordered tree log is identical, including the answers. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open Drift FiatShamir.Blake3 Ironwood.Commitment
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

variable {d : Digest} {l : History} {h : Online.Log} {c : Codec} {k : Key}
  {o : Offer h c} {b : Counters.Block}

theorem absent : index l b = l.length ↔ ∀ e ∈ l, family e.input ≠ some b := by
  simp [index,List.findIdx_eq_length]

theorem present : index l b < l.length ↔ ∃ e ∈ l, family e.input = some b := by
  simp [index,List.findIdx_lt_length]

theorem stable_index (used : index l b < l.length) (t : History) :
    index (l ++ t) b = index l b := by
  unfold index at *
  rw [List.findIdx_append,ite_eq_left used]

inductive Routed (l : History) (h : Online.Log) (c : Codec) (b : Counters.Block) :
    Offer h c → Prop
  | header (r : Verifier.Recovery.FirstCommitment) (fresh : h.lookup (pinRequest (stamp r l.length)) = none) :
    Routed l h c b (pinOffer (stamp r l.length) b fresh)
  | trial (s : Online.Stamp) (p : Online.EntryPin)
      (reserved : h.lookup (pinRequest s) = some p.points)
      (fresh : h.lookup (initialRequest s p b) = none) :
    Routed l h c b (initialOffer s p b fresh)
  | later {o : Offer h c}
      (noPin : ∀ s, o.query ≠ pinRequest s)
      (noInitial : ∀ s p a, o.query ≠ initialRequest s p a)
      (ready : ∀ s p, o.query.1 = .inner s p ∨ o.query.1 = .bridge s p →
        h.lookup (pinRequest s) = some p.points)
      (apart : ∀ y k, family k ≠ some b → o.update y k = c k) :
    Routed l h c b o

def EntryName (q : Request) :=
  (∃ s, q = pinRequest s) ∨ ∃ s p b, q = initialRequest s p b

theorem route (picked : entryRule d l h c k = some o) :
    ∃ b, family k = some b ∧ index l b = l.length ∧ Routed l h c b o ∧ EntryName o.query := by
  cases hit : family k with
  | none => rw [skip hit] at picked; contradiction
  | some b =>
    by_cases first : index l b = l.length
    · refine ⟨b,rfl,first,?_⟩
      simp [entryRule,hit,guard,first,Option.bind] at picked
      cases src : source d l b with
      | none => simp [src] at picked
      | some s =>
        cases s with
        | header =>
          simp [src,issuePin] at picked
          obtain ⟨fresh,rfl⟩ := picked
          exact ⟨.header _ fresh,.inl ⟨_,rfl⟩⟩
        | reply p =>
          cases info : Entry.atInner d l k with
          | none => simp [src,issueTrial,info] at picked
          | some a =>
            obtain ⟨x,r,v,n⟩ := a
            cases prior : h.lookup (pinRequest (stamp r (index l p))) with
            | none => simp [src,issueTrial,info,prior,Option.bind] at picked
            | some points =>
              simp [src,issueTrial,info,prior,Option.bind] at picked
              obtain ⟨fresh,rfl⟩ := picked
              exact ⟨.trial _ _ prior fresh,.inr ⟨_,_,_,rfl⟩⟩
    · rw [repeated hit first] at picked; contradiction

theorem Routed.outside (route : Routed l h c b o) (y : Online.Oracle o.query)
    (ne : family k ≠ some b) : o.update y k = c k := by
  cases route
  · apply untouched; intro i eq; exact ne (eq ▸ family_key _ _)
  · apply untouched; intro i eq; exact ne (eq ▸ family_key _ _)
  · rename_i apart; exact apart y k ne

/-- Additional draws may only update a fresh squeeze family. A later
inner or bridge request has to show its pin was already reserved. -/
structure Schedule (d : Digest) where
  rule : Rule
  entry : ∀ {l h c k o}, (ancestry l k.1).2.length ≤ 4 →
    entryRule d l h c k = some o → rule l h c k = some o
  routed : ∀ {l h c k o}, rule l h c k = some o →
    ∃ b, family k = some b ∧ index l b = l.length ∧ Routed l h c b o

def entryOnly (d : Digest) : Schedule d := by
  refine ⟨entryRule d,fun _ h => h,?_⟩
  intro l h c k o hit
  obtain ⟨b,key,fresh,act,_⟩ := route hit
  exact ⟨b,key,fresh,act⟩

variable {plan : Schedule d}

theorem Walk.clear (walk : Walk plan.rule l h c)
    (unused : ∀ e ∈ l, family k ≠ none → family e.input ≠ family k) :
    c k = id := by
  induction walk with
  | start => rfl
  | pass _ _ _ _ ih => exact ih fun e mem => unused e (List.mem_append_left _ mem)
  | assign _ _ picked y a ih =>
    obtain ⟨b,hit,_,act⟩ := plan.routed picked
    rw [act.outside y (k := k) (by
      intro eq
      exact unused _ (List.mem_append_right _ (List.mem_singleton_self _)) (by simp [eq])
        (hit.trans eq.symm))]
    exact ih fun e mem => unused e (List.mem_append_left _ mem)

theorem Walk.group (walk : Walk plan.rule l h c)
    (fresh : index l b = l.length) (n : ℕ) : Clear c b n := by
  intro i
  apply walk.clear
  simp only [family_key]
  exact fun e mem _ => absent.mp fresh e mem

def decode (c : Codec) (e : Drift.Entry Answer) : Drift.Entry Answer :=
  ⟨e.input,c e.input e.output⟩

theorem Walk.projection (walk : Walk plan.rule l h c) :
    (Online.raw h).map (decode c) = l := by
  induction walk with
  | start => rfl
  | pass _ _ _ _ ih =>
    unfold Online.raw rawKey
    rw [Outer.Family.same,List.map_append,ih]
    rfl
  | @assign l h c k o prev _ picked y a ih =>
    obtain ⟨b,hit,first,act⟩ := plan.routed picked
    have eq : (Online.raw h).map (decode (o.update y)) = (Online.raw h).map (decode c) := by
      apply List.map_congr_left
      intro e mem
      have old : decode c e ∈ l := ih ▸ List.mem_map.mpr ⟨e,mem,rfl⟩
      simp only [decode,act.outside y (k := e.input) (absent.mp first (decode c e) old)]
    unfold Online.raw rawKey
    rw [Outer.Family.same,Outer.Family.other h y o.structured,List.map_append,eq,ih]
    rfl

theorem Walk.tree (walk : Walk plan.rule l h c) :
    treeLog (Online.raw h) = treeLog l := by
  conv => rhs; rw [← walk.projection]
  unfold treeLog
  rw [List.filter_map]
  change _ = (treeLog (Online.raw h)).map (decode c)
  symm
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro e mem
  have flag := of_decide_eq_true (List.mem_filter.mp mem).2
  have eq := walk.clear (k := e.input) fun _ _ ne => False.elim (ne (family_merkle _ flag))
  simp [decode,eq]

end Ironwood.Boundary.Simulator
