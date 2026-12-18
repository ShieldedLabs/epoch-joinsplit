import Proofs.Compiler.Placement.Invocations
import Proofs.Compiler.Gates

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof.Invocation
open CompiledWitness

/-- Check coverage in the reverse direction. Every active invocation in
the compiled circuit must occur in the proposed witness schedule. -/
def covers (C : ChipCircuit) (xs : List Invocation) : Bool :=
  let seen := Std.HashSet.ofList (xs.map address)
  xs.all (fun a => decide (a.index < a.group.invocations)) &&
  C.groups.toList.all fun g => (List.range g.invocations).all fun i => seen.contains (g.wordBase,i)

variable {C : ChipCircuit} {xs ys : List Invocation} {W : Witness C.numWords}

def Valid (W : Witness C.numWords) (a : Invocation) :=
  a.group ∈ C.groups.toList ∧ a.group.body.LocalHolds (a.group.pinVal W a.index)

def Gates (W : Witness C.numWords) (xs : List Invocation) := ∀ a ∈ xs, Valid W a

theorem Gates.append (x : Gates W xs) (y : Gates W ys) : Gates W (xs ++ ys) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (x a) (y a)

theorem gates_map {ι} {jobs : List ι} {loc : ι → Invocation} (ok : ∀ j, Valid W (loc j)) :
    Gates W (jobs.map loc) := by
  intro a ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  exact ok j

private theorem sameGroup (words : checkWords C.numWords C.publicWords C.groups.toList)
    {g h : ChipGroup} (a : g ∈ C.groups.toList) (b : h ∈ C.groups.toList)
    (ag : 0<g.invocations) (ah : 0<h.invocations) (e : g.wordBase=h.wordBase) : g=h := by
  have left := locateWord words a ag (off:=0) (Nat.two_pow_pos _)
  have right := locateWord words b ah (off:=0) (Nat.two_pow_pos _)
  simp only [Nat.zero_mul,Nat.add_zero,e] at left right
  exact congrArg Prod.fst (Option.some.inj (left.symm.trans right))

theorem Gates.all (sat : Gates W xs) (words : checkWords C.numWords C.publicWords C.groups.toList)
    (complete : covers C xs) :
    ∀ g ∈ C.groups.toList, ∀ i<g.invocations, g.body.LocalHolds (g.pinVal W i) := by
  intro g hg i hi
  obtain ⟨live,hit⟩ := Bool.and_eq_true_iff.mp complete
  have mem := List.all_eq_true.mp (List.all_eq_true.mp hit g hg) i (List.mem_range.mpr hi)
  simp only [Std.HashSet.contains_ofList,List.contains_iff_mem,List.mem_map] at mem
  obtain ⟨a,ha,eq⟩ := mem
  have active := of_decide_eq_true (List.all_eq_true.mp live a ha)
  obtain ⟨member,gates⟩ := sat a ha
  have group := sameGroup words member hg (Nat.zero_lt_of_lt active) (Nat.zero_lt_of_lt hi)
    (congrArg Prod.fst eq)
  have index : a.index=i := congrArg Prod.snd eq
  rw [group,index] at gates
  exact gates

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof.Invocation
