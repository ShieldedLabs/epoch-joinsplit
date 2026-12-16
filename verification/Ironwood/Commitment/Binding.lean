module

public import Ironwood.Commitment.Tree

/-!
Freeze a root the first time it occurs as the first half of a block.
This includes speculative queries to *any* counter of the entry XOF.
The cut can be reconstructed from a replay log without knowing which
of the prover's attempts eventually succeeded.
-/

@[expose] public section
noncomputable section
namespace Ironwood.Commitment
open DriftLab FiatShamir.Blake3

def Seen (l : History) (d : Digest) := ∃ e ∈ l, e.input.2.1.1 = d

def snapshot (l : History) (d : Digest) : Root :=
  ⟨l.takeWhile (fun e => e.input.2.1.1 != d), d⟩

variable {l : History} {d : Digest}

theorem Seen.of_lookup {k : Key} {a : Answer k}
    (look : l.lookup k = some a) : Seen l k.2.1.1 :=
  ⟨_, Log.mem_of_lookup look, rfl⟩

theorem Seen.bound (seen : Seen l d) : (snapshot l d).bound l := by
  induction l with
  | nil => simp [Seen] at seen
  | cons a l ih =>
    by_cases eq : a.input.2.1.1 = d
    · exact ⟨a,l,by simp [snapshot,eq],eq⟩
    · have old : Seen l d := by simpa [Seen,eq] using seen
      obtain ⟨e,t,cut,ref⟩ := ih old
      refine ⟨e,t,?_,ref⟩
      simpa [snapshot,eq] using congrArg (List.cons a) cut

/-- Read the snapshot before answering *any* query carrying this root.
    If it occurred earlier, both sides select that same earlier prefix. -/
theorem snapshot_before (h : History) (e : Entry Answer) (t : History)
    (ref : e.input.2.1.1 = d) :
    snapshot (h ++ [e] ++ t) d = snapshot h d := by
  induction h with
  | nil => simp [snapshot, ref]
  | cons a h ih =>
    by_cases eq : a.input.2.1.1 = d
    · simp [snapshot, eq]
    · simpa [snapshot, eq] using ih

/-- All accepted sparse openings agree with their respective entry words. -/
def Binding (iv : Digest) (log : History) : Prop :=
  ∀ {α : Type} (s : Layout α), s.iv = iv → ∀ {root}, Seen log root →
    ∀ {n} (p : Proof α n), (p.hash s 0).replay log = some root →
    ∀ (i : Fin (2^n)) (x : α), p.opening 0 i.val = some x →
      (snapshot log root).word s n i = some x

theorem Safe.binding {iv : Digest} (ok : Safe iv l) : Binding iv l := by
  intro α s eq root seen n p run i x opened
  exact Root.authentic s _ (eq.symm ▸ ok) seen.bound run opened

/-- A single loss for any number of commitments in an adaptive experiment. -/
theorem extraction {X : Type} (iv : Digest) (p : Algo Answer X) :
    p.prob (fun log _ => ¬ Binding iv log) ≤ p.expect [] (fun log _ => cost log) :=
  (p.prob_le_of_replay fun _ _ _ bad ok => bad (Safe.binding ok)).trans (failure iv p)

end Ironwood.Commitment
