import Boundary.Compression.Recognition

/-! First-touch routing for the two entry challenges. No attempt to
guess missing parent points from a partial counter log. They are exactly
the earlier structured reply at the parent's first occurrence. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open Drift FiatShamir.Blake3 Ironwood.Commitment
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

def issuePin (l : History) (h : Online.Log) (c : Codec) (b : Counters.Block) :
    Option (Offer h c) :=
  let s := stamp (Header.commitment b.2) l.length
  if fresh : h.lookup (pinRequest s) = none then some (pinOffer s b fresh) else none

def issueTrial (d : Digest) (l : History) (h : Online.Log) (c : Codec) (k : Key)
    (b p : Counters.Block) : Option (Offer h c) := do
  let (_,r,v,_) ← Entry.atInner d l k
  let s := stamp r (index l p)
  let points ← h.lookup (pinRequest s)
  let pin : Online.EntryPin := ⟨points,fun i => Verifier.Recovery.value (v i)⟩
  if fresh : h.lookup (initialRequest s pin b) = none then
    some (initialOffer s pin b fresh)
  else none

def entryRule (d : Digest) : Rule := fun l h c k => do
  let b ← family k
  guard (index l b = l.length)
  match source d l b with
  | some .header => issuePin l h c b
  | some (.reply p) => issueTrial d l h c k b p
  | none => none

theorem skip {d : Digest} {l : History} {h : Online.Log} {c : Codec} {k : Key}
    (other : family k = none) : entryRule d l h c k = none := by simp [entryRule,other]

theorem repeated {d : Digest} {l : History} {h : Online.Log} {c : Codec} {k : Key}
    {b : Counters.Block} (hit : family k = some b) (old : index l b ≠ l.length) :
    entryRule d l h c k = none := by simp [entryRule,hit,guard,old]

variable (f : Channel.Table) (d : Digest) (x : Security.Public) (r : Verifier.Recovery.FirstCommitment)
    (v : Entry.Values) (n : BitVec 64) {l t : History} {e : Drift.Entry Answer}
    {h : Online.Log} {c : Codec}

theorem entry_rule (good : ¬Entry.Bad d (l ++ [e] ++ t))
    (seen : ∀ k ∈ Entry.prelude f d x r v, Log.lookup (l ++ [e] ++ t) k = some (f k))
    (current : family e.input = some (Entry.parent f d x r))
    (first : index l (Entry.parent f d x r) = l.length)
    (fresh : h.lookup (pinRequest (stamp r l.length)) = none) :
    entryRule d l h c e.input =
      some (pinOffer (stamp r l.length) (Entry.parent f d x r) fresh) := by
  have eq : Counters.blockOf e.input = Entry.parent f d x r := by
    unfold family at current; split at current <;> simp_all only [Option.some.injEq,reduceCtorEq]
  have src := header_source f d x r v good seen eq
  have middle : Header.commitment (Entry.parent f d x r).2 = r := rfl
  simp [entryRule,current,guard,first,src,issuePin,middle]
  exact fresh

def pin (points : Entry.Pins) (v : Entry.Values) : Online.EntryPin :=
  ⟨points,fun i => Verifier.Recovery.value (v i)⟩

theorem trial_rule (good : ¬Entry.Bad d (l ++ [e] ++ t))
    (seen : ∀ k ∈ Entry.prelude f d x r v, Log.lookup (l ++ [e] ++ t) k = some (f k))
    (current : family e.input = some (Entry.child f d x r v n))
    (first : index l (Entry.child f d x r v n) = l.length)
    {points : Entry.Pins}
    (prior : h.lookup (pinRequest (stamp r (index l (Entry.parent f d x r)))) = some points)
    (fresh : h.lookup (initialRequest (stamp r (index l (Entry.parent f d x r)))
      (pin points v) (Entry.child f d x r v n)) = none) :
    entryRule d l h c e.input = some (initialOffer (stamp r (index l (Entry.parent f d x r)))
      (pin points v) (Entry.child f d x r v n) fresh) := by
  have eq : Counters.blockOf e.input = Entry.child f d x r v n := by
    unfold family at current; split at current <;> simp_all only [Option.some.injEq,reduceCtorEq]
  have src := (child_source f d x r v n good seen eq).1
  have earlier := (Entry.spine f d x r v seen).2
  obtain ⟨cv,msg⟩ := Prod.mk.inj eq
  have info := Entry.before_inner d good (earlier.trans (congrArg some cv.symm)) msg
  unfold pin at fresh ⊢
  simp [entryRule,current,guard,first,src,issueTrial,info,prior,Option.bind,fresh]

end Ironwood.Boundary.Simulator
