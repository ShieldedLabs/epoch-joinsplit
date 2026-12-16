import Proofs.Arithmetic.Residues.Fold

namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueFold
open PackedAdder ResidueCompress

def chunk (p n off k : Nat) : BusWord := Array.ofFn fun i : Fin k =>
  if off+i.val < n then [p+(off+i.val)] else []

def chunks (p n k : Nat) : Nat → Nat → List BusWord
  | 0, _ => []
  | count+1, off => chunk p n off k :: chunks p n k count (off+k)

private theorem chunkRead (w : Nat → Bool) (p n off k : Nat) :
    ResidueCompress.read w (chunk p n off k) k = (ResidueSplit.word w p n / 2^off) % 2^k := by
  change (decode w _ k).toNat = (BitVec.ofNat k (ResidueSplit.word w p n / 2^off)).toNat
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [decode_bit _ _ hi,BitVec.getLsbD_ofNat,decide_eq_true hi,Bool.true_and,Nat.testBit_div_two_pow]
  simp only [chunk,bit,Array.getElem?_ofFn,hi,↓reduceDIte,Option.getD_some,ResidueSplit.word,BitVec.testBit_toNat]
  rw [Nat.add_comm i off]
  split
  · rename_i h
    simp [consecutive,decode_bit _ _ h]
  · rename_i h
    rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    rfl

theorem chunksRead (w : Nat → Bool) (p n k count off : Nat) (covered : n ≤ off+k*count) :
    Nat.ModEq (2^k-1) (total k w (chunks p n k count off)) (ResidueSplit.word w p n / 2^off) := by
  let x := ResidueSplit.word w p n
  induction count generalizing off with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero] at covered
    have h : x < 2^off := (decode w (consecutive p) n).isLt.trans_le (Nat.pow_le_pow_right (by decide) covered)
    change 0 ≡ x/2^off [MOD 2^k-1]
    rw [Nat.div_eq_of_lt h]
  | succ count ih =>
    simp only [Nat.mul_succ] at covered
    have tail := ih (off+k) (by omega)
    change (ResidueCompress.read w (chunk p n off k) k + total k w (chunks p n k count (off+k))) ≡ x/2^off [MOD 2^k-1]
    rw [chunkRead]
    refine (tail.add_left _).trans ?_
    change ((x/2^off)%2^k+x/2^(off+k)) ≡ x/2^off [MOD 2^k-1]
    rw [Nat.pow_add,←Nat.div_div_eq_div_mul]
    let a := x/2^off
    let m := 2^k
    have pos : 0<m := Nat.two_pow_pos k
    have radix : Nat.ModEq (m-1) 1 m := by
      rw [show m=1+(m-1) by omega] at ⊢
      simp [Nat.ModEq]
    have eqn := (radix.mul_right (a/m)).add_left (a%m)
    simpa only [Nat.one_mul,Nat.mod_add_div] using eqn

def wideCheck (body : ChipBody) (e p r n k : Nat) : Bool :=
  let count := (n+k-1)/k
  0 < k && n ≤ k*count && cascade body k r (count+1) (e,r+k) (chunks p n k count 0)

theorem wide_sound {body : ChipBody} {e p r n k : Nat} (ok : wideCheck body e p r n k)
    {w : Nat → Bool} (one : w 0 = true) (sat : body.LocalHolds w) :
    Nat.ModEq (2^k-1) (ResidueSplit.word w p n) (ResidueSplit.word w r k) := by
  simp only [wideCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  have source := chunksRead w p n k ((n+k-1)/k) 0 (by simpa using ok.1.2)
  simpa using source.symm.trans (cascade_sound ok.1.1 one sat _ _ _ ok.2)

structure Site where
  gate : Nat
  input : Nat
  result : Nat
  bits : Nat
  k : Nat
  deriving Inhabited

/-- Candidate gates are indexed by both the first input pin and the first
compressor output. The proof checks the whole cascade from that gate onward. -/
def locateWide (chip : ChipDef) : Option (Array Site) := do
  let mut expected : Std.HashMap (Nat × Nat) (Nat × Nat × Nat) := {}
  for step in chip.steps do
    if let .mersenneFold r p n k := step then
      if n > 2*k then expected := expected.insert (p,r+k) (r,n,k)
  let mut found : Std.HashSet (Nat × Nat) := {}
  let mut sites := #[]
  for e in [:64*chip.body.packets] do
    if let #[p,first] := chip.body.localC.pins e then
      let key := (p,first)
      if let some (r,n,k) := expected[key]? then
        if !found.contains key && wideCheck chip.body e p r n k then
          sites := sites.push ⟨e,p,r,n,k⟩
          found := found.insert key
  guard (found.size == expected.size)
  return sites

end Ironwood.R1CS.Circuit.JoinSplit.ResidueFold
