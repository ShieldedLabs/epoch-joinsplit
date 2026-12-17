import Proofs.Recovery.Dimensions

/-! Test a private placement against the actual frame spans and copy
references of the certified circuit. Clearing unallocated pairs is then
valid for *any* satisfying witness, regardless of how it was produced. -/
namespace Ironwood.Boundary.Placement
open Ironwood.R1CS

abbrev pairs := 2^20
abbrev size := pairs + 117

def readTable (b : ByteArray) : IO (Array ℕ) := do
  unless b.size = 4 * size do throw <| IO.userError "wrong placement length"
  let mut a := Array.mkEmpty size
  for i in [:size] do
    let k := 4*i
    let word := b[k]!.toNat + 256 * (b[k+1]!.toNat +
      256 * (b[k+2]!.toNat + 256 * b[k+3]!.toNat))
    a := a.push word
  return a

def live (a : Array Nat) (word : Nat) :=
  word < 26 || (word/2 < pairs && a.getD (word/2) pairs < pairs)

def covers (a : Array Nat) (C : ChipCircuit) : Bool :=
  (C.groups.all fun g => (List.range g.invocations).all fun i =>
    (List.range g.body.usedWords).all fun off => live a (g.wordBase+i*g.body.wordStride+off)) &&
  (C.ports.all fun p => p.words.all (live a) && p.runs.all fun r => live a r.word)

def trim (a : Array Nat) {n : Nat} (w : Witness n) : Witness n :=
  fun i => if live a i.val then w i else 0

variable {a : Array Nat} {C : ChipCircuit}

private theorem preserves {n : Nat} (w : Witness n) (f : PacketRow)
    (ok : ∀ k, CoveredForm (fun i => live a i) (f k)) :
    evalPacketRow (trim a w) f = evalPacketRow w f := by
  apply congrArg pack64
  funext k
  unfold evalBitForm
  rw [← Array.foldl_toList,← Array.foldl_toList]
  suffices ∀ (xs : List BitRef), (∀ r ∈ xs, live a r.word) → ∀ b,
      xs.foldl (fun x r => x ^^ (trim a w).bit r.word r.bit) b =
      xs.foldl (fun x r => x ^^ w.bit r.word r.bit) b from
    this _ (fun r h => ok k r (Array.mem_toList_iff.mp h)) false
  intro xs
  induction xs with
  | nil => intros; rfl
  | cons r rs ih =>
    intro all b
    have same : (trim a w).bit r.word r.bit = w.bit r.word r.bit := by
      simp only [Witness.bit,trim,all r (by simp),ite_true]
    simp only [List.foldl_cons,same]
    exact ih (fun s h => all s (List.mem_cons_of_mem _ h)) _

theorem trim_satisfies (kernel : Certified C) (ok : covers a C)
    {x : Witness C.publicWords} {w : Witness C.numWords} (sat : C.Satisfies x w) :
    C.Satisfies x (trim a w) := by
  simp only [covers,Bool.and_eq_true,Array.all_eq_true_iff_forall_mem,
    List.all_eq_true,List.mem_range] at ok
  obtain ⟨gates,copies⟩ := ChipCircuit.compiledSupport (C := C) (covered := fun i => live a i)
    (by simp [live]) (fun g m => kernel.certificate.root.placement.pins g (Array.mem_toList_iff.mpr m))
    ok.1 (fun p h => (ok.2 p h).1) (fun p h => (ok.2 p h).2)
  refine ⟨⟨sat.1.1,sat.1.2.1,?_,?_⟩,?_,?_⟩
  · simpa only [Witness.bit,trim,show live a 0 = true by simp [live],ite_true] using sat.1.2.2.1
  · intro i
    have small : i.val < 26 := kernel.certificate.publicSize ▸ i.isLt
    have keep : live a i.val := by simp [live,small]
    simpa only [trim,keep,ite_true] using sat.1.2.2.2 i
  · intro r
    have ha := preserves w (C.toInstance.a r) (fun k => (gates r k).1)
    have hb := preserves w (C.toInstance.b r) (fun k => (gates r k).2.1)
    have hc := preserves w (C.toInstance.c r) (fun k => (gates r k).2.2)
    exact (congrArg₂ (fun u v : Word => u &&& v) ha hb).trans ((sat.2.1 r).trans hc.symm)
  · intro r
    exact (preserves w (C.toInstance.copy r) (copies r)).trans (sat.2.2 r)

end Ironwood.Boundary.Placement
