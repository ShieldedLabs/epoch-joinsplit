import Proofs.Arithmetic.Residues.HintWords

namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
open Reduction PastaResidues

abbrev HintList := List Leaf
def HintList.accepts (done : HintList) (w : Witness) := ∀ l∈done, l.validInput w
def canonicalInputs (args : List Span) (w : Witness) := ∀ x∈args, x.read w<pallas

private def safeOperands (l : Leaf) (xs : List Span) := xs.all fun x =>
  decide (x.disjoint l.quotient ∧ x.disjoint l.remainder)

private def writable (l : Leaf) (base : Nat) (args : List Span) (done : HintList) :=
  decide (base≤l.quotient.pin ∧ base≤l.remainder.pin ∧ l.quotient.disjoint l.remainder ∧
    l.maxCanonical < 2^l.quotient.bits*pallas ∧ pallas≤2^l.remainder.bits) &&
  safeOperands l (args++done.flatMap Leaf.spans++l.inputs) &&
  l.inputs.all (fun x => decide (x∈args++done.map Leaf.remainder))

/-- Compute one division hint from the operand words in its true dependency
order. The disjointness checks preserve earlier quotients and remainders even
when the production allocates returns before their quotient registers. -/
private theorem writeOne {l : Leaf} {base : Nat} {args : List Span} {done : HintList} (ok : writable l base args done)
    (w : Witness) (valid : canonicalInputs args w ∧ done.accepts w) :
    ∃ v, Agree base w v ∧ canonicalInputs args v ∧ HintList.accepts (l::done) v := by
  simp only [writable,Bool.and_eq_true,and_assoc,decide_eq_true_eq] at ok
  obtain ⟨qLow,rLow,disjoint,capacity,rWidth,safe,ready⟩ := ok
  let n := l.lhs w
  let q := n/pallas
  let r := n%pallas
  have small : ∀x∈l.inputs, x.read w<pallas := by
    intro x hx
    have src := of_decide_eq_true (List.all_eq_true.mp ready x hx)
    rcases List.mem_append.mp src with input|prev
    · exact valid.1 x input
    · obtain ⟨prior,occupied,rfl⟩ := List.mem_map.mp prev
      exact (valid.2 prior occupied).2
  have qFit : q<2^l.quotient.bits := (Nat.div_lt_iff_lt_mul (by decide : 0<pallas)).mpr (l.lhsBound small |>.trans_lt capacity)
  have rFit : r<pallas := Nat.mod_lt n (by decide)
  let u := l.quotient.write w q
  let v := l.remainder.write u r
  have same {x : Span} (member : x∈args++done.flatMap Leaf.spans++l.inputs) : x.read v=x.read w := by
    have side := of_decide_eq_true (List.all_eq_true.mp safe x member)
    exact (Span.other side.2 u r).trans (Span.other side.1 w q)
  have qv : l.quotient.read v=q := (Span.other disjoint u r).trans (l.quotient.written w qFit)
  have rv : l.remainder.read v=r := l.remainder.written u (rFit.trans_le rWidth)
  refine ⟨v,agree_trans (agree_lower (l.quotient.keep w q) qLow) (agree_lower (l.remainder.keep u r) rLow),
    fun x hx => (same (by simp [hx])).trans_lt (valid.1 _ hx),fun x hx => ?_⟩
  rcases List.mem_cons.mp hx with sameLeaf|prev
  · subst x
    refine ⟨?_,rv.trans_lt rFit⟩
    change l.lhs v=pallas*l.quotient.read v+l.remainder.read v
    rw [l.inputCongr (fun x h => same (List.mem_append_right _ h)),qv,rv]
    exact (Nat.div_add_mod n pallas).symm
  · exact x.validCongr (fun s hs => same (by simp [List.mem_flatMap.mpr ⟨x,prev,hs⟩])) (valid.2 x prev)

private def planHints (base : Nat) (args : List Span) (done : HintList) : List Leaf → Bool
  | [] => true
  | l::ls => writable l base args done && planHints base args (l::done) ls

private theorem fillHints (base : Nat) (args : List Span) (done todo : HintList)
    (ok : planHints base args done todo) (w : Witness) (valid : canonicalInputs args w ∧ done.accepts w) :
    ∃ v, Agree base w v ∧ canonicalInputs args v ∧ ∀ l∈done++todo, l.validInput v := by
  induction todo generalizing done w with
  | nil => exact ⟨w,fun _ _ => rfl,valid.1,by simpa only [List.append_nil] using (show ∀ l∈done, l.validInput w from valid.2)⟩
  | cons l ls ih =>
    obtain ⟨current,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨u,ku,h⟩ := writeOne current w valid
    obtain ⟨v,kv,hargs,all⟩ := ih (l::done) tail u h
    refine ⟨v,agree_trans ku kv,hargs,fun x hx => all x ?_⟩
    simpa only [List.mem_append,List.mem_cons,or_assoc,or_left_comm,or_comm] using hx

structure Hints (fs : FieldBatch) (base top : Nat) (args : List Span) : Type where
  plan : HintList
  ready : planHints base args [] plan
  cover : ∀ p∈fs, p.1∈plan
  before : ∀ p∈fs, p.1.earlier top

def hintWriter (fs : FieldBatch) (base top : Nat) (args : List Span) : Option (Hints fs base top args) := do
  let items := fs.toList.map Prod.fst
  let prior := fun x y : Leaf => decide (x.quotient.pin≤y.quotient.pin)
  let todo := items.mergeSort prior
  if h : planHints base args [] todo then
    if fits : fs.all (fun p => p.1.earlier top) then
      return ⟨todo,h,by
        intro p hp
        exact (List.mergeSort_perm items prior).mem_iff.mpr (List.mem_map_of_mem (by simpa using hp)),
        fun p hp => Array.all_eq_true_iff_forall_mem.mp fits p hp⟩
    else none
  else none

private theorem validBefore {l : Leaf} {pin : Nat} {w z : Witness} (earlier : l.earlier pin)
    (ext : Agree pin w z) (ok : l.validInput w) : l.validInput z :=
  l.validCongr (fun x h => preserveWord ext (of_decide_eq_true (List.all_eq_true.mp earlier x h))) ok

theorem Hints.complete {fs base top args} (h : Hints fs base top args) (w : Witness) (input : canonicalInputs args w) :
    ∃ v, Agree base w v ∧ ∀ z, Agree top v z → fs.valid z := by
  obtain ⟨v,kv,_,valid⟩ := fillHints base args [] h.plan h.ready w ⟨input,fun _ h => False.elim (List.not_mem_nil h)⟩
  exact ⟨v,kv,fun z ext p hp => validBefore (h.before p hp) ext (valid p.1 (by simpa using h.cover p hp))⟩

end Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
