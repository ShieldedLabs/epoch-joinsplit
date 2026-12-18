import Proofs.Compiler.Witness.Batch
import Std.Data.HashSet.Lemmas

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof

/-- One independently addressed frame invocation. The projection to two
natural numbers is the compiled witness write address. -/
structure Invocation where
  group : ChipGroup
  index : Nat

def Invocation.address (a : Invocation) := (a.group.wordBase,a.index)

def Invocation.Kept {n} (a : Invocation) (old now : Witness n) :=
  ∀ k≤64*a.group.body.usedWords, a.group.pinVal now a.index k=a.group.pinVal old a.index k

def Invocation.Active (a : Invocation) (C : ChipCircuit) := a.group∈C.groups.toList ∧ a.index<a.group.invocations

def Invocation.Outside (a : Invocation) (occupied : List Invocation) :=
  ∀ b∈occupied, b.address≠a.address

def Invocation.Untouched {C : ChipCircuit} (occupied : List Invocation) (old next : Witness C.numWords) :=
  ∀ a : Invocation, a.Active C → a.Outside occupied → a.Kept old next

theorem Invocation.Kept.trans {n a} {old mid next : Witness n} (h : Invocation.Kept a old mid)
    (h' : a.Kept mid next) : a.Kept old next := fun k hk => (h' k hk).trans (h k hk)

theorem Invocation.Untouched.trans {C : ChipCircuit} {occupied} {old mid next : Witness C.numWords}
    (x : Invocation.Untouched (C:=C) occupied old mid) (y : Invocation.Untouched (C:=C) occupied mid next) :
    Invocation.Untouched (C:=C) occupied old next := fun a member apart => (x a member apart).trans (y a member apart)

theorem Invocation.Untouched.batch {C : ChipCircuit} {old next : Witness C.numWords} {ι : Type}
    (jobs : List ι) (all : ∀ i, i ∈ jobs) (loc : ι → Invocation)
    (keep : ∀ g∈C.groups.toList, ∀ i<g.invocations, (∀ j, (loc j).address ≠ (g.wordBase,i)) →
      ∀ k≤64*g.body.usedWords, g.pinVal next i k = g.pinVal old i k) :
    Invocation.Untouched (C:=C) (jobs.map loc) old next :=
  fun a ha miss => keep a.group ha.1 a.index ha.2 fun j => miss _ (List.mem_map.mpr ⟨j,all j,rfl⟩)

theorem Invocation.Untouched.append {C : ChipCircuit} {xs ys} {old mid next : Witness C.numWords}
    (x : Invocation.Untouched (C:=C) xs old mid) (y : Invocation.Untouched (C:=C) ys mid next) :
    Invocation.Untouched (C:=C) (xs ++ ys) old next := fun a ha miss =>
  (x a ha (fun b hb => miss b (List.mem_append_left _ hb))).trans
    (y a ha (fun b hb => miss b (List.mem_append_right _ hb)))

/-- Fast disjointness test for compiled frame invocation addresses. -/
def Invocation.separate (occupied others : List Invocation) : Bool :=
  let addresses := Std.HashSet.ofList (occupied.map address)
  others.all fun a => !addresses.contains a.address

theorem Invocation.outsideOfSeparate {occupied others} (h : separate occupied others) {a} (mem : a∈others) :
    a.Outside occupied := by
  intro b hb eqn
  have missed := List.all_eq_true.mp h a mem
  have present : a.address∈occupied.map address := List.mem_map.mpr ⟨b,hb,eqn⟩
  simp only [Std.HashSet.contains_ofList,List.contains_iff_mem.mpr present,Bool.not_true,Bool.false_eq_true] at missed

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
