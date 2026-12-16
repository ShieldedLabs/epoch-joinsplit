import Std.Data.HashMap
import Proofs.Compiler.Witness.Batch

namespace Ironwood.R1CS.CompiledWitness

/-- Check the proposed inverse on every job. The finite index makes the
artifact check linear even when many invocations share one frame group. -/
def uniqueAddresses? {ι : Type} [DecidableEq ι] (indices : List ι) (h : ∀ i,i∈indices) (addr : ι → Nat × Nat) :
    Option (PLift (Function.Injective addr)) := do
  let a := indices.toArray
  let m := indices.zipIdx.foldl (fun (t : Std.HashMap (Nat×Nat) Nat) (i,k) => t.insert (addr i) k) {}
  let back := fun id => a[m[id]?.getD a.size]?
  if ok : indices.all (fun j => decide (back (addr j)=some j)) then
    have inv (j : ι) : back (addr j)=some j := of_decide_eq_true (List.all_eq_true.mp ok j (h j))
    return ⟨fun {x y} eqn => Option.some.inj ((inv x).symm.trans ((congrArg back eqn).trans (inv y)))⟩
  else none

/-- A dependent array indexed in constant time. The checked index equality
allows the stored element to be read at its precise dependent type. -/
def collectFin? {n : Nat} {α : Fin n → Type} (f : (i : Fin n) → Option (α i)) :
    Option ((i : Fin n) → α i) := do
  let values ← Vector.ofFnM fun i => (f i).map (fun x => (⟨i,x⟩ : Sigma α))
  if h : (List.finRange n).all (fun i => decide ((values.get i).1=i)) then
    return fun i => (of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange _))) ▸ (values.get i).2
  else none

end Ironwood.R1CS.CompiledWitness
