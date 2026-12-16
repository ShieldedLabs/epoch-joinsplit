import Proofs.Arithmetic.Binary.PackedAdder
import Circuit.JoinSplit.Group

/-! Sparse-matrix contract for the ten-bit positional Sinsemilla lookups.
The ordered leaf indicators occupy pins 1031 through 2054. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalLookup
open PackedAdder

private def flag (level index : Nat) : List Nat :=
  if level = 0 then (if index = 0 then [0,10] else [10])
  else [7+2^(level+1)+index]

private def branch (level i : Nat) :=
  if i % 2 = 0 then [0,9-level] else [9-level]

private def flagGate (b : ChipBody) (level i : Nat) :=
  gateAt b (2^(level+2)+i-4) (flag level (i/2)) (branch level i) (flag (level+1) i)

def selectedTerms (table : Array Nat) (bit first n : Nat) :=
  ((List.range n).filter fun i => (table[i]?.getD 0).testBit bit).map (first+·)

private abbrev terms (table : Array Nat) (bit n : Nat) := selectedTerms table bit 1031 n

private def outputGate (b : ChipBody) (table : Array Nat) (bit : Nat) :=
  gateAt b (2044+bit) [0] (terms table bit 1024 ++ [2055+bit]) []

def check (d : ChipDef) (table : Array Nat) : Bool :=
  table.size == 1024 && d.inputBits == 10 && d.localBits == 2564 && d.calls.isEmpty &&
  d.output == Array.ofFn (fun i : Fin 510 => #[2055+i.val]) &&
  (List.range 9).all (fun r => (List.range (2^(r+2))).all (flagGate d.body r)) &&
  (List.range 510).all (outputGate d.body table) && 2554 ≤ 64*d.body.packets &&
  ((List.range (64*d.body.packets-2554)).all fun j => gateAt d.body (2554+j) [] [] [])

private structure Gates (b : ChipBody) (table : Array Nat) : Prop where
  flags : ∀ r < 9, ∀ i < 2^(r+2), flagGate b r i
  output : ∀ k < 510, outputGate b table k
  padding : ∀ e, 2554 ≤ e → e < 64*b.packets → gateAt b e [] [] []

private theorem gates {d : ChipDef} {table : Array Nat} (ok : check d table) : Gates d.body table := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨⟨_,flags⟩,out⟩,_⟩,pad⟩ := ok
  refine ⟨flags,out,fun e he h => ?_⟩
  simpa only [show 2554+(e-2554) = e by omega] using pad (e-2554) (by omega)

def Inputs (w : Nat → Bool) (digit : Fin 1024) : Prop :=
  ∀ j : Fin 10, w (1+j.val) = digit.val.testBit j.val

private def expected (digit : Fin 1024) (r i : Nat) :=
  decide (i = digit.val / 2^(9-r))

theorem bitSplit (n k : Nat) : n/2^k = 2*(n/2^(k+1)) + (n.testBit k).toNat := by
  have bit : n/2^k%2 = 1 ↔ n.testBit k = true := by
    rw [Nat.mod_two_eq_one_iff_testBit_zero,Nat.testBit_div_two_pow,Nat.zero_add]
  have h := Nat.mod_add_div (n / 2^k) 2
  rw [Nat.div_div_eq_div_mul,← Nat.pow_succ] at h
  have small := Nat.mod_lt (n / 2^k) (by decide : 0 < 2)
  cases b : n.testBit k <;> simp_all <;> omega

private theorem topFlag {w digit} (inp : Inputs w digit) (unit : w 0 = true) (i : Nat) (hi : i < 2) :
    parity w (flag 0 i) = expected digit 0 i := by
  have top := inp ⟨9,by decide⟩
  change w 10 = _ at top
  have split := bitSplit digit.val 9
  have small : digit.val / 2^10 = 0 := Nat.div_eq_of_lt digit.isLt
  rw [small] at split
  cases i with
  | zero => cases bit : digit.val.testBit 9 <;> simp_all [flag,parity,expected] <;> omega
  | succ i =>
    have : i = 0 := by omega
    subst i
    cases bit : digit.val.testBit 9 <;> simp_all [flag,parity,expected] <;> omega

private theorem childRule {w digit} (inp : Inputs w digit) (unit : w 0 = true)
    {r i : Nat} (hr : r < 9) :
    (expected digit r (i/2) && parity w (branch r i)) = expected digit (r+1) i := by
  let k := 8-r
  have hk : k < 10 := by dsimp [k]; omega
  have b := inp ⟨k,hk⟩
  have idx : 1+k = 9-r := by dsimp [k]; omega
  rw [idx] at b
  have split := bitSplit digit.val k
  have hprev : 9-r = k+1 := by omega
  have hnext : 9-(r+1) = k := by omega
  simp only [expected,hprev,hnext,branch]
  by_cases even : i%2=0 <;> cases bit : digit.val.testBit k <;>
    simp_all [parity] <;> omega

private theorem flags {b table w digit} (g : Gates b table) (sat : b.LocalHolds w)
    (unit : w 0 = true) (inp : Inputs w digit) :
    ∀ r < 10, ∀ i < 2^(r+1), parity w (flag r i) = expected digit r i := by
  intro r
  induction r with
  | zero => intro _ i hi; exact topFlag inp unit i hi
  | succ r ih =>
    intro hr i hi
    have child := gateAt_sound (g.flags r (by omega) i hi) sat
    have parent : i/2 < 2^(r+1) := by rw [Nat.pow_succ] at hi; omega
    rw [ih (by omega) (i/2) parent,childRule inp unit (by omega)] at child
    exact child.symm

theorem readSelectedTerms (w : Nat → Bool) (table : Array Nat) {size : Nat} (digit : Fin size) (k first : Nat)
    (leaves : ∀ j < size, w (first+j) = decide (j = digit.val)) :
    ∀ n ≤ size, parity w (selectedTerms table k first n) = (decide (digit.val < n) && (table[digit.val]?.getD 0).testBit k) := by
  intro n
  induction n with
  | zero => simp [selectedTerms,parity]
  | succ n ih =>
    intro bound
    have previous := ih (by omega)
    simp only [selectedTerms,List.range_succ,List.filter_append,List.map_append,parity_append] at ⊢
    change (parity w (selectedTerms table k first n) ^^ _) = _
    rw [previous]
    by_cases eqn : n = digit.val
    · subst n
      cases b : (table[digit.val]?.getD 0).testBit k <;> simp [b,parity,leaves _ digit.isLt]
    · have same : digit.val < n+1 ↔ digit.val < n := by omega
      cases b : (table[n]?.getD 0).testBit k <;> simp [b,parity,leaves n (by omega),eqn,same]

/-- Every local satisfying assignment returns all 510 point bits for the
specific digit encoded in its ten input pins. -/
theorem sound {d : ChipDef} {table w digit} (ok : check d table) (sat : d.body.LocalHolds w)
    (unit : w 0 = true) (inp : Inputs w digit) (k : Nat) (hk : k < 510) :
    w (2055+k) = (table[digit.val]?.getD 0).testBit k := by
  have g := gates ok
  have leaves : ∀ j < 1024, w (1031+j) = decide (j = digit.val) := by
    intro j hj
    simpa [flag,expected,parity] using flags g sat unit inp 9 (by decide) j hj
  have read := readSelectedTerms w table digit k 1031 leaves 1024 (by decide)
  have out := gateAt_sound (g.output k hk) sat
  simp only [parity_append,parity,Bool.xor_false,unit,Bool.true_and,read,
    decide_eq_true digit.isLt] at out
  have eqBits (a b : Bool) (h : (a ^^ b) = false) : b = a := by cases a <;> cases b <;> simp_all
  exact eqBits _ _ out

/-- Fill the indicator tree and result pins for an input digit. The original
unit and ten input pins remain available to the parent frame. -/
def witness (w : Nat → Bool) (table : Array Nat) (digit : Fin 1024) (p : Nat) : Bool :=
  if p ≤ 10 then w p else if p < 2055 then
    let h := p-7
    let depth := h.log2
    decide (h - 2^depth = digit.val / 2^(10-depth))
  else (table[digit.val]?.getD 0).testBit (p-2055)

private theorem keep {w table digit} {p : Nat} (hp : p ≤ 10) :
    witness w table digit p = w p := by simp [witness,hp]

private theorem witnessInput {w table digit} (inp : Inputs w digit) : Inputs (witness w table digit) digit := by
  intro j
  rw [keep (by omega)]
  exact inp j

private theorem honestFlag {w table digit} (inp : Inputs w digit) (unit : w 0 = true)
    (r : Nat) (hr : r < 10) (i : Nat) (hi : i < 2^(r+1)) :
    parity (witness w table digit) (flag r i) = expected digit r i := by
  cases r with
  | zero => exact topFlag (witnessInput inp) ((keep (by decide)).trans unit) i hi
  | succ r =>
    let n := r+2
    have hn : 2 ≤ n ∧ n ≤ 10 := by dsimp [n]; omega
    have lower : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn.1
    have upper : 2^n ≤ 1024 := Nat.pow_le_pow_right (by decide : 0 < 2) hn.2
    have log : (2^n+i).log2 = n := (Nat.log2_eq_iff (by omega)).mpr
      ⟨by omega,by rw [Nat.pow_succ 2 n]; change i < 2^n at hi; omega⟩
    change i < 2^n at hi
    change (witness w table digit (7+2^n+i) ^^ false) = _
    simp only [witness,ite_eq_right (show ¬7+2^n+i ≤ 10 by omega),
      ite_eq_left (show 7+2^n+i < 2055 by omega),show 7+2^n+i-7 = 2^n+i by omega,log,
      show 2^n+i-2^n = i by omega,Bool.xor_false,expected,show 10-n = 9-(r+1) by omega]

private theorem flagAddress (e : Nat) (he : e < 2044) :
    ∃ r < 9, ∃ i < 2^(r+2), e = 2^(r+2)+i-4 := by
  let h := e+4
  have positive : h ≠ 0 := by dsimp [h]; omega
  have lo : 2 ≤ h.log2 := (Nat.le_log2 positive).mpr (by dsimp [h];omega)
  have upper : h.log2 < 11 := (Nat.log2_lt positive).mpr (by dsimp [h];omega)
  have bounds := (Nat.log2_eq_iff positive).mp (Eq.refl h.log2)
  rw [Nat.pow_succ] at bounds
  refine ⟨h.log2-2,by omega,h-2^h.log2,?_,?_⟩ <;> rw [show h.log2-2+2 = h.log2 by omega] <;>
    dsimp [h] at * <;> omega

theorem complete {d : ChipDef} {table w digit} (ok : check d table) (unit : w 0 = true)
    (inp : Inputs w digit) : d.body.LocalHolds (witness w table digit) := by
  have g := gates ok
  let a := witness w table digit
  have one : a 0 = true := (keep (by decide)).trans unit
  have input : Inputs a digit := witnessInput inp
  intro e
  by_cases f : e.val < 2044
  · obtain ⟨r,hr,i,hi,eqn⟩ := flagAddress e.val f
    change HoldsAt d.body a e.val
    rw [eqn]
    apply (gateAt_iff (g.flags r hr i hi) a).mpr
    have small : i/2 < 2^(r+1) := by rw [Nat.pow_succ] at hi; omega
    rw [honestFlag inp unit r (by omega) (i/2) small, honestFlag inp unit (r+1) (by omega) i hi]
    exact childRule input one hr
  by_cases o : e.val < 2554
  · let k := e.val-2044
    have hk : k < 510 := by dsimp [k]; omega
    change HoldsAt d.body a e.val
    rw [show e.val = 2044+k by omega]
    apply (gateAt_iff (g.output k hk) a).mpr
    have leaves : ∀ j < 1024, a (1031+j) = decide (j = digit.val) := by
      intro j hj
      simpa [a,flag,expected,parity] using honestFlag (table := table) inp unit 9 (by decide) j hj
    have val : a (2055+k) = (table[digit.val]?.getD 0).testBit k := by
      simp [a,witness,show ¬2055+k≤10 by omega,show ¬2055+k<2055 by omega]
    simp [parity_append,parity,one,val,readSelectedTerms a table digit k 1031 leaves 1024 (by decide),digit.isLt]
  · exact (gateAt_iff (g.padding e.val (by omega) e.isLt) a).mpr rfl

def readDigit (w : Nat → Bool) : Fin 1024 :=
  ⟨(decode w (consecutive 1) 10).toNat,(decode w (consecutive 1) 10).isLt⟩

theorem readInputs (w : Nat → Bool) : Inputs w (readDigit w) := by
  intro j
  rw [readDigit,BitVec.testBit_toNat,decode_bit _ _ j.isLt]
  simp [consecutive,parity]

/-- Physical output of an arbitrary satisfying invocation, indexed by its own
ten packed input bits. The checker also binds these output pins to the frame ABI. -/
theorem placed {C : ChipCircuit} {g : ChipGroup} {i : Nat} {d : ChipDef} {table : Array Nat}
    {pub : Witness C.publicWords} {W : Witness C.numWords} (sat : C.Satisfies pub W)
    (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    (member : g ∈ C.groups.toList) (active : i < g.invocations)
    (ok : check {d with body := g.body} table) (k : Fin 510) :
    g.pinVal W i (2055+k.val) = (table[(readDigit (g.pinVal W i)).val]?.getD 0).testBit k.val :=
  sound ok (C.frameHolds_of_checkedPlacement layout sat member active) sat.1.2.2.1
    (readInputs _) k.val k.isLt

end Ironwood.R1CS.Circuit.JoinSplit.PositionalLookup
