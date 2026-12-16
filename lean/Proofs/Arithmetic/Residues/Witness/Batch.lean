import Proofs.Arithmetic.Residues.Witness.Division

namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
open Reduction ResidueFold

abbrev FieldBatch := Array (Leaf × Schedule)
def FieldBatch.valid (fs : FieldBatch) (w : Witness) := ∀ p∈fs, p.1.validInput w
abbrev Observed := List (Nat × Span)
def Observed.known (ks : Observed) (s : Schedule) (w : Witness) := ∀ p∈ks, treeFact s p.1 p.2 w

private inductive Job where
  | canonical (i : Nat) | low (i : Nat) | tree (j : Nat) (x : Span) | signed (j : Nat) (neg : Bool) (i : Nat)
  deriving DecidableEq

/-- Addresses order the native shared-operand schedule. A successful
construction independently checks every gate at the carried program cursor. -/
private def jobs (fs : FieldBatch) (s : Schedule) : Option (List Job) := do
  let mut todo : List (Nat × Job) := []
  for i in [:fs.size] do
    let (l,p) ← fs[i]?
    todo := (p.canonicalGate,.canonical i)::(p.lowAddress.1,.low i)::todo
    for j in widths do
      for x in l.spans do
        let t ← s.tree j x
        todo := (t.wide.gate,.tree j x)::todo
      for neg in [false,true] do
        todo := ((p.branch j neg).1,.signed j neg i)::todo
  pure ((todo.eraseDups.mergeSort (fun a b => a.1≤b.1)).map Prod.snd)

private def fieldAt (fs : FieldBatch) (i : Nat) : Option {p : Leaf × Schedule // p∈fs} :=
  if h : i<fs.size then some ⟨fs[i],Array.getElem_mem ..⟩ else none

def canonicalBlock (b : ChipBody) (a : Address) (l : Leaf) : Option (Block b a l.validInput (fun _ => True)) := do
  if ok : l.remainder.bits=255 ∧ l.remainder.pin+255≤a.2 ∧ ResidueCanonical.check b a.1 l.remainder.pin a.2 then
    return ⟨(a.1+254,a.2+125),Nat.le_add_right ..,by
      intro w unit input
      have value := (input w (fun _ _ => rfl)).2
      change ResidueSplit.word w _ _ < _ at value
      rw [ok.1] at value
      obtain ⟨v,kv,gates⟩ := ResidueCanonical.complete ok.2.2 w unit ok.2.1 value
      exact ⟨v,kv,fun z ext => ⟨fun i lo hi => (show a.1+(i-a.1)=i by omega) ▸ gates z ext _ (by omega),trivial⟩⟩⟩
  else none

private def State (fs : FieldBatch) (s : Schedule) (ks : Observed) := fun w => fs.valid w ∧ ks.known s w

private structure Progress (b : ChipBody) (a : Address) (fs : FieldBatch) (s : Schedule) (ks : Observed) where
  observed : Observed
  block : Block b a (State fs s ks) (State fs s observed)

private def step (b : ChipBody) (a : Address) (fs : FieldBatch) (s : Schedule) (ks : Observed) (job : Job) :
    Option (Progress b a fs s ks) := do
  match job with
  | .canonical i =>
    let ⟨p,h⟩ ← fieldAt fs i
    let c ← canonicalBlock b a p.1
    return ⟨ks,c.refine _ _ (fun _ st => st.1 p h) (fun _ st _ => st)⟩
  | .low i =>
    let ⟨p,h⟩ ← fieldAt fs i
    let c ← lowBlock b a p.1 p.2
    return ⟨ks,c.refine _ _ (fun _ st => (st.1 p h).1) (fun _ st _ => st)⟩
  | .tree j x =>
    let c ← oneTree b a s j x
    return ⟨(j,x)::ks,c.refine _ _ (fun _ _ => trivial) (by
      intro w st new
      refine ⟨st.1,fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl|prev
      · exact new
      · exact st.2 p prev)⟩
  | .signed j neg i =>
    let ⟨p,h⟩ ← fieldAt fs i
    if available : p.1.spans.all (fun x => decide ((j,x)∈ks)) then
      let c ← signedBlock b a p.1 s j neg
      return ⟨ks,c.refine _ _ (fun w st => ⟨(st.1 p h).1,fun x hx =>
        st.2 (j,x) (of_decide_eq_true (List.all_eq_true.mp available x hx))⟩) (fun _ st _ => st)⟩
    else none

private def sequence (b : ChipBody) (a : Address) (fs : FieldBatch) (s : Schedule) (ks : Observed) :
    List Job → Option (Block b a (State fs s ks) (fun _ => True))
  | [] => some ((Block.pass b a _).refine _ _ (fun _ h => h) (fun _ _ _ => trivial))
  | job::rest => do
    if pos : 0<a.2 then
      let head ← step b a fs s ks job
      let tail ← sequence b head.block.stop fs s head.observed rest
      return head.block.thenDo (tail.refine _ _ (fun _ h => h.2) (fun _ _ _ => trivial)) pos
    else none

/-- Covers arbitrary mixtures of square, product and linear operations.
Shared tree witnesses are constructed once and retained for every consumer. -/
def batchWriter (b : ChipBody) (a : Address) (fs : FieldBatch) : Option (Block b a fs.valid (fun _ => True)) := do
  let (_ ,s) ← fs[0]?
  let work ← jobs fs s
  let c ← sequence b a fs s [] work
  return c.refine _ _ (fun _ st => ⟨st,fun _ h => False.elim (List.not_mem_nil h)⟩) (fun _ _ _ => trivial)

end Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
