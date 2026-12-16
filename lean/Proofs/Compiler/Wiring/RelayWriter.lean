import Proofs.Compiler.Wiring.BusWriter

namespace Ironwood.R1CS.Circuit.JoinSplit.BusWriter

def outside {n} (bus : Fin n → Region) (p : Nat) := (List.finRange n).all fun i => !(bus i).contains p

theorem unchanged {n bus data old p} (safe : @outside n bus p) : write bus data old p=old p := by
  have absent : (List.finRange n).find? (fun i => (bus i).contains p)=none := by
    apply List.find?_eq_none.mpr
    intro j mem yes
    have no := List.all_eq_true.mp safe j mem
    simp [yes] at no
  simp only [write,absent]

def clearOf {n m} (bus : Fin n → Region) (fixed : Fin m → Region) :=
  (List.finRange n).all fun i => (List.finRange m).all fun j =>
    decide ((bus i).start+(bus i).width≤(fixed j).start ∨ (fixed j).start+(fixed j).width≤(bus i).start)

theorem outsideFixed {n m bus fixed} (clear : @clearOf n m bus fixed) (j : Fin m) (k : Nat) (within : k<(fixed j).width) :
    outside bus ((fixed j).start+k) := by
  apply List.all_eq_true.mpr
  intro i hi
  have sep := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp clear i hi) j (List.mem_finRange _))
  simp only [Region.contains,Bool.not_eq_true',decide_eq_false_iff_not]
  rcases sep with h|h <;> omega

def clearOfGates {n} (bus : Fin n → Region) (b : ChipBody) :=
  [Side.a,.b,.c].all fun s => (b.csr s).columns.all (outside bus)

private theorem onSupport {b : ChipBody} {w z : Nat → Bool} (s : Side)
    (same : ∀ p, p∈(b.csr s).columns → z p=w p) (e : Nat) : b.evalLocal s z e=b.evalLocal s w e := by
  unfold ChipBody.evalLocal
  rw [←Array.foldl_toList,←Array.foldl_toList]
  have fold (xs : List Nat) (h : ∀ p∈xs,z p=w p) (a : Bool) :
      xs.foldl (fun x p => x ^^ z p) a=xs.foldl (fun x p => x ^^ w p) a := by
    induction xs generalizing a with
    | nil => rfl
    | cons p ps ih => simp only [List.foldl_cons,h p (by simp)];exact ih (fun i hi => h i (by simp [hi])) _
  apply fold
  intro p hp
  have mem : p∈(b.csr s).pins e := Array.mem_toList_iff.mp hp
  obtain ⟨i,hi,found⟩ := Array.mem_extract_iff_getElem.mp mem
  rw [←found]
  exact same _ (Array.getElem_mem ..)

theorem holds {n bus b old} (clear : @clearOfGates n bus b) (data) (prior : b.LocalHolds old) :
    b.LocalHolds (write bus data old) := by
  have agree (s : Side) (p) (inColumns : p∈(b.csr s).columns) : write bus data old p=old p := by
    apply unchanged
    obtain ⟨i,hi,found⟩ := Array.mem_iff_getElem.mp inColumns
    rw [←found]
    exact Array.all_eq_true.mp (List.all_eq_true.mp clear s (by cases s <;> simp)) i hi
  intro e
  rw [onSupport .a (agree .a),onSupport .b (agree .b),onSupport .c (agree .c)]
  exact prior e

end Ironwood.R1CS.Circuit.JoinSplit.BusWriter
