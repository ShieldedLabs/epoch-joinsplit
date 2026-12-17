module

public import Ironwood.Commitment.Layout
public import Ironwood.Commitment.Projection
public import Ironwood.Outer.Terminal

/-!
The verifier hashes a parsed multiproof containing the restored tuples.
The analysis replaces each successful opening by a read from the partial
word. Links and the terminal check use the same replacement.
-/

@[expose] public section
noncomputable section
namespace Ironwood.Commitment
open DriftLab Binary Folding FiatShamir.Blake3 Ironwood.Outer Projection

variable {F : Type} [Field F] {s : Schedule} {l : History} {root : Digest}

/-- The wire supplies all lanes but zero. The tree contains only
    sibling digests and indices into the sample, never extra lane values. -/
structure Opening (F : Type) (s : Schedule) where
  sent : Fin s.queries → Sent F s.shape.depth
  tree : Proof (Fin s.queries) s.logN

/-- Verification needs only the public root, the opening and the raw oracle.
    The predicate also rules out an incomplete proof at a requested position. -/
def Opening.check (o : Opening F s) (fmt : Layout (Cube s.shape.depth F)) (root : Digest)
    (path : Path F s.shape.depth 0) (pos : Fin s.queries ↪ s.Position)
    (y : Fin s.queries → F) : Algo Answer Prop :=
  let tree := o.tree.map fun j => restore path (y j) (o.sent j)
  (tree.hash fmt 0).bind fun d => .done
    (d = root ∧ coefficient path ≠ 0 ∧ ∀ j, o.tree.opening 0 (pos j).val = some j)

/-- The interface shared by both links and the terminal disclosure.
    The same word must work for every path, sample and accepted proof. -/
def Reads (s : Schedule) (fmt : Layout (Cube s.shape.depth F)) (l : History)
    (root : Digest) (word : s.Word F) : Prop :=
  ∀ {path pos y} (o : Opening F s),
    (o.check fmt root path pos y).replay l = some True →
    ∀ j, (word (pos j)).map (fun x => path.apply x Fin.elim0) = some (y j)

variable {fmt : Layout (Cube s.shape.depth F)}

theorem reads_of_openings (s : Schedule) (fmt : Layout (Cube s.shape.depth F)) (word : s.Word F)
    (auth : ∀ p : Proof (Cube s.shape.depth F) s.logN, (p.hash fmt 0).replay l = some root →
      ∀ (i : s.Position) x, p.opening 0 i.val = some x → word i = some x) :
    Reads s fmt l root word := by
  intro path pos y o run j
  simp only [Opening.check, Algo.replay_bind, Option.bind_eq_some_iff, Algo.replay,
    Option.some.injEq, eq_iff_iff, iff_true] at run
  obtain ⟨_,hash,rfl,ok,opened⟩ := run
  have value := auth _ hash (pos j) (restore path (y j) (o.sent j))
    (by rw [Proof.opening_map, opened j, Option.map_some])
  rw [value, Option.map_some, project path ok]

/-- At a link these are exactly the scalars used on the right of the
    sampled equations. The remaining validity checks are unchanged. -/
theorem Opening.link {K : Type} {b : Shape} {y : Fin s.queries → F}
    (L : Link F s.Position K s.shape b s.queries)
    (z : Link.Opened F s.Position s.shape b s.queries)
    (o : Opening F s) (read : Reads s fmt l root L.old.word)
    (run : (o.check fmt root z.prior.1.path z.sample.2 y).replay l = some True) :
    ∀ j, L.leaf z j = some (y j) :=
  read o run

/-- In stage three the verifier itself supplies the scalars by encoding
    the reconstructed terminal column. -/
theorem Opening.terminal [Fintype F] (v : Terminal.View₃ F) (x : Terminal.Exit F)
    (h : Terminal.Column F) (c : Terminal.Draw) (o : Opening F Third.schedule)
    {fmt : Layout (Cube Third.shape.depth F)}
    (read : Reads Third.schedule fmt l root v.word)
    (run : (o.check fmt root x.path c.2
      (fun j => v.encode (h Fin.elim0) (c.2 j))).replay l = some True) :
    Terminal.accept v x h c ↔ c.1 = 0 ∧ x.exact h := by
  have hits : ∀ j, v.matchesAt x.path h (c.2 j) := by
    intro j
    apply (matches_exit v x.path h (c.2 j)).mpr
    exact read o run j
  exact ⟨fun pass => ⟨pass.1,pass.2.1⟩, fun pass => ⟨pass.1,pass.2,hits⟩⟩

namespace LaneCodec

/-- The adversary may choose all three roots, reuse them or abandon them. -/
def Consistent (l : History) : Prop :=
  ∀ a b c : Digest,
    let w := words l a b c
    (Seen l a → Reads First.schedule first l a w.1) ∧
    (Seen l b → Reads Second.schedule second l b w.2.1) ∧
    (Seen l c → Reads Third.schedule third l c w.2.2)

theorem extraction {X : Type} (p : Algo Answer X) :
    p.prob (fun log _ => ¬ Consistent log) ≤ p.expect [] (fun log _ => cost log) := by
  refine le_trans (p.prob_le_of_replay ?_) (Commitment.extraction iv p)
  intro log _ _ bad bind
  apply bad
  intro a b c
  exact ⟨fun h => reads_of_openings First.schedule first _ (bind first rfl h),
    fun h => reads_of_openings Second.schedule second _ (bind second rfl h),
    fun h => reads_of_openings Third.schedule third _ (bind third rfl h)⟩

end LaneCodec
end Ironwood.Commitment
