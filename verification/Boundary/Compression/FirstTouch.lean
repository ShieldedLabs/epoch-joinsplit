import Boundary.Compression.Routing

/-! Cut an online execution at the first counter of a family. The
private answer is permanent, as is the decoding map on that family.
The cut only uses the order of first answers, never counter order. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open Drift FiatShamir.Blake3 Ironwood.Commitment
open scoped Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

variable {d : Digest} {l : History} {h : Online.Log} {c : Codec} {k : Key}
  {o : Offer h c} {b : Counters.Block}

theorem miss_snoc {q j : Request} {y : Online.Oracle j} (miss : h.lookup q = none)
    (ne : j ≠ q) : Log.lookup (h ++ [⟨j,y⟩]) q = none := by
  rw [Log.lookup_append,miss]
  simp [Log.lookup,ne]

variable {plan : Schedule d}

theorem Walk.free_pin (walk : Walk plan.rule l h c) (r : Verifier.Recovery.FirstCommitment) {i : ℕ}
    (le : l.length ≤ i) (fits : i < 2^128) : h.lookup (pinRequest (stamp r i)) = none := by
  induction walk with
  | start => rfl
  | pass _ _ _ _ ih =>
    simp only [List.length_append,List.length_singleton] at le
    exact miss_snoc (ih (by omega)) (by simp [rawKey,pinRequest])
  | @assign l h c k o prev _ picked y a ih =>
    simp only [List.length_append,List.length_singleton] at le
    refine miss_snoc (miss_snoc (ih (by omega)) ?_) (by simp [rawKey,pinRequest])
    obtain ⟨b,_,_,act⟩ := plan.routed picked
    cases act with
    | later noPin _ _ _ => exact noPin _
    | header s _ =>
      change pinRequest (stamp s l.length) ≠ _
      rw [Ne,pin_iff,stamp_iff (by omega) fits]
      omega
    | trial => simp [initialOffer,offer,initialRequest,pinRequest]

theorem Walk.free_trial (walk : Walk plan.rule l h c) (s : Online.Stamp) (p : Online.EntryPin)
    (fresh : index l b = l.length) : h.lookup (initialRequest s p b) = none := by
  rw [absent] at fresh
  induction walk with
  | start => rfl
  | pass _ _ _ _ ih =>
    exact miss_snoc (ih fun e he => fresh e (List.mem_append_left _ he))
      (by simp [rawKey,initialRequest])
  | @assign l h c k o prev _ picked y a ih =>
    refine miss_snoc (miss_snoc (ih fun e he => fresh e (List.mem_append_left _ he)) ?_)
      (by simp [rawKey,initialRequest])
    obtain ⟨b',hit,_,act⟩ := plan.routed picked
    have ne : b' ≠ b := fun eq =>
      fresh _ (List.mem_append_right _ (List.mem_singleton_self _)) (eq ▸ hit)
    cases act with
    | later _ noInitial _ _ => exact noInitial _ _ _
    | header => simp [pinOffer,offer,initialRequest,pinRequest]
    | trial s' p' _ _ =>
      change initialRequest s' p' b' ≠ _
      simp [initial_iff,ne]

def Stored (h : Online.Log) (c : Codec) (b : Counters.Block)
    {u : Online.Log} {a : Codec} (o : Offer u a) :=
  ∃ y : Online.Oracle o.query, h.lookup o.query = some y ∧
    ∀ k, family k = some b → c k = o.update y k

def Cut (rule : Rule) (l : History) (h : Online.Log) (c : Codec) (b : Counters.Block) :=
  ∃ (m : History) (e : Drift.Entry Answer) (t : History) (u : Online.Log) (a : Codec),
    l = m ++ [e] ++ t ∧ Walk rule m u a ∧ family e.input = some b ∧
    index m b = m.length ∧ u <+: h ∧
    ∀ o, rule m u a e.input = some o → Stored h c b o

theorem Cut.extend {rule : Rule} {l' : History} {h' : Online.Log} {c' : Codec}
    (cut : Cut rule l h c b) (left : l <+: l') (right : h <+: h')
    (same : ∀ k, family k = some b → c' k = c k) : Cut rule l' h' c' b := by
  obtain ⟨m,e,t,u,a,eq,walk,hit,first,pre,stored⟩ := cut
  obtain ⟨v,rfl⟩ := left
  refine ⟨m,e,t ++ v,u,a,by simp [eq],walk,hit,first,pre.trans right,?_⟩
  intro o picked
  obtain ⟨y,read,update⟩ := stored o picked
  refine ⟨y,?_,fun k hk => (same k hk).trans (update k hk)⟩
  obtain ⟨w,rfl⟩ := right
  rw [Log.lookup_append,read]
  rfl

theorem new_touch {e : Drift.Entry Answer} (first : index l b = l.length)
    (used : index (l ++ [e]) b < (l ++ [e]).length) : family e.input = some b := by
  obtain ⟨j,mem,hit⟩ := present.mp used
  rcases List.mem_append.mp mem with old | curr
  · exact False.elim (absent.mp first _ old hit)
  simpa [List.mem_singleton.mp curr] using hit

theorem Walk.first (walk : Walk plan.rule l h c)
    (used : index l b < l.length) : Cut plan.rule l h c b := by
  induction walk with
  | start => simp at used
  | @pass l h c k prev _ plain a ih =>
    rcases (List.findIdx_le_length (xs := l) (p := fun e => decide (family e.input = some b))).lt_or_eq with old | here
    · exact (ih old).extend (List.prefix_append ..) (List.prefix_append ..) fun _ _ => rfl
    · exact ⟨l,_,[],h,c,by simp,prev,new_touch here used,here,List.prefix_append ..,
        fun o picked => by rw [plain] at picked; contradiction⟩
  | @assign l h c k o prev _ picked y a ih =>
    rcases (List.findIdx_le_length (xs := l) (p := fun e => decide (family e.input = some b))).lt_or_eq with old | here
    · refine (ih old).extend (List.prefix_append ..) ⟨_,(List.append_assoc ..).symm⟩ ?_
      obtain ⟨b',hit,first,act⟩ := plan.routed picked
      intro i hi
      apply act.outside
      intro eq
      have same := Option.some.inj (hi.symm.trans eq)
      subst b'
      exact old.ne first
    · refine ⟨l,_,[],h,c,by simp,prev,new_touch here used,here,⟨_,(List.append_assoc ..).symm⟩,?_⟩
      intro w selected
      cases Option.some.inj (picked.symm.trans selected)
      refine ⟨y,?_,fun _ _ => rfl⟩
      rw [List.append_assoc,Log.lookup_append,o.fresh]
      simp [Log.lookup]

end Ironwood.Boundary.Simulator
