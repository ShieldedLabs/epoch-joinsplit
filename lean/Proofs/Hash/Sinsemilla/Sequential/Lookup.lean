import Proofs.Hash.Sinsemilla.Lookup
import Proofs.Arithmetic.Binary.ForwardGates

/-! Physical specification of the factored selector for Orchard 605. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.SplitLookup
open PackedAdder Reduction PositionalLookup

private def literal (pin : Nat) (bit : Bool) := if bit then [pin] else [0,pin]

/-- Check the four products on each path of a five-bit tree. -/
private def path (b : ChipBody) (base gate j : Nat) :=
  let lit := fun i => literal (1+base+i) (j.testBit i)
  let a := gate + j/8
  let c := gate + 4 + j/4
  let d := gate + 12 + j/2
  let e := gate + 28 + j
  gateAt b a (lit 4) (lit 3) [11+a] && gateAt b c [11+a] (lit 2) [11+c] &&
    gateAt b d [11+c] (lit 1) [11+d] && gateAt b e [11+d] (lit 0) [11+e]

def check (d : ChipDef) (table : Array Nat) :=
  let b := d.body
  table.size == 1024 && d.inputBits == 10 && d.localBits == 1664 && d.calls.isEmpty &&
  d.output == Array.ofFn (fun k : Fin 510 => #[1155+k.val]) &&
  (List.range 32).all (fun j => path b 0 0 j && path b 5 60 j) &&
  (List.range 1024).all (fun i => gateAt b (120+i) [99+i/32] [39+i%32] [131+i]) &&
  (List.range 510).all (fun k => gateAt b (1144+k) [0] (selectedTerms table k 131 1024 ++ [1155+k]) []) &&
  Forward.check b 0 11 1654 &&
  (List.range (64*b.packets-1654)).all (fun i => gateAt b (1654+i) [] [] [])

private theorem lit {w : Nat → Bool} (one : w 0=true) (pin : Nat) (bit : Bool) :
    parity w (literal pin bit) = (w pin == bit) := by
  cases bit <;> simp [literal,parity,one]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem match5 : ∀ x j : Fin 32,
    ((x.val.testBit 4 == j.val.testBit 4) && (x.val.testBit 3 == j.val.testBit 3) &&
     (x.val.testBit 2 == j.val.testBit 2) && (x.val.testBit 1 == j.val.testBit 1) &&
     (x.val.testBit 0 == j.val.testBit 0)) = decide (j.val=x.val) := by decide

private theorem atHalf {b : ChipBody} {w : Nat → Bool} (one : w 0=true)
    (sat : b.LocalHolds w) {base gate j : Nat} (hj : j<32) (ok : path b base gate j)
    (v : Fin 32) (read : ∀ i, i < 5 → w (1+base+i) = v.val.testBit i) :
    w (11+(gate+28+j)) = decide (j=v.val) := by
  simp only [path,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨a,c⟩,d⟩,e⟩ := ok
  have first := (gateAt_sound a sat).symm
  have second := (gateAt_sound c sat).symm
  have third := (gateAt_sound d sat).symm
  have last := (gateAt_sound e sat).symm
  simp only [lit one,parity,Bool.xor_false] at first second third last
  rw [last,third,second,first,read 4 (by decide),read 3 (by decide),read 2 (by decide),
    read 1 (by decide),read 0 (by decide)]
  exact match5 v ⟨j,hj⟩

theorem sound {d : ChipDef} {table w digit} (ok : check d table) (sat : d.body.LocalHolds w)
    (one : w 0 = true) (inp : Inputs w digit) (k : Fin 510) :
    w (1155+k.val) = (table[digit.val]?.getD 0).testBit k.val := by
  simp only [check,Bool.and_eq_true,and_assoc,List.all_eq_true,List.mem_range] at ok
  obtain ⟨_,_,_,_,_,paths,combine,output,_⟩ := ok
  have leaves : ∀ i < 1024, w (131+i) = decide (i = digit.val) := by
    intro i hi
    have lo := atHalf one sat (by omega : i%32<32) (paths _ (by omega)).1
      ⟨digit.val%32,by omega⟩ (by
        intro j hj
        rw [show 1+0+j=1+j by omega,inp ⟨j,by omega⟩]
        change _ = (digit.val%2^5).testBit j
        rw [Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and])
    have high := atHalf one sat (by omega : i/32<32) (paths _ (by omega)).2
      ⟨digit.val/32,by omega⟩ (by
        intro j hj
        rw [show 1+5+j=1+(5+j) by omega,inp ⟨5+j,by omega⟩]
        change _ = (digit.val/2^5).testBit j
        rw [Nat.testBit_div_two_pow]; simp [Nat.add_comm])
    have cross := (gateAt_sound (combine i hi) sat).symm
    simp only [parity,Bool.xor_false] at cross
    rw [cross,show 99+i/32=11+(60+28+i/32) by omega,high,
      show 39+i%32=11+(0+28+i%32) by omega,lo]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    omega
  have get := readSelectedTerms w table digit k.val 131 leaves 1024 (by decide)
  have out := gateAt_sound (output k.val k.isLt) sat
  simp only [parity_append,parity,Bool.xor_false,one,Bool.true_and,get,decide_eq_true digit.isLt] at out
  have cancel (a b : Bool) (h : (a ^^ b) = false) : b=a := by cases a <;> cases b <;> simp_all
  exact cancel _ _ out

theorem complete {d : ChipDef} {table : Array Nat} (ok : check d table) (w : Nat → Bool) :
    ∃ v, Agree 11 w v ∧ ∀ z, Agree 1665 v z → d.body.LocalHolds z := by
  simp only [check,Bool.and_eq_true,and_assoc] at ok
  obtain ⟨_,_,_,_,_,_,_,_,program,pad⟩ := ok
  obtain ⟨v,keep,all⟩ := Forward.complete program w
  refine ⟨v,keep,fun z ext i => ?_⟩
  change HoldsAt _ _ i.val
  by_cases lt : i.val<1654
  · simpa using all z ext i.val lt
  · have e := List.all_eq_true.mp pad (i.val-1654) (List.mem_range.mpr (by have := i.isLt; omega))
    rw [show 1654+(i.val-1654)=i.val by omega] at e
    exact (gateAt_iff e z).mpr rfl

end Ironwood.R1CS.Circuit.JoinSplit.SplitLookup
