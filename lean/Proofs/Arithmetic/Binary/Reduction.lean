import Proofs.Arithmetic.Reduction.Correctness
import Circuit.Pallas

/-! The binary Toom product frame finishes with a checked integer
reconstruction of quotient times p plus its canonical remainder. Its
dividend consists of arbitrary affine result bits of the integer multiplier. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.BinaryReduction
open PackedAdder Reduction

def start (q e : Nat) : Cursor :=
  ⟨#[baseReg ⟨1,0⟩ q 255,baseReg ⟨0,1⟩ (q+255) 255,⟨⟨0,0⟩,#[]⟩],q+510,e⟩

def number (w : Nat → Bool) (p : Nat) := (decode w (consecutive p) 255).toNat

def bit (xs : Bus) (i : Nat) := (xs[i]?.getD #[]).toList

def wide (w : Nat → Bool) (xs : Bus) := (decode w (bit xs) 510).toNat

theorem validStart (w : Nat → Bool) (q e : Nat) : Reduction.Valid (start q e) w (number w q) (number w (q+255)) := by
  intro b hb
  simp only [start,List.mem_toArray,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl
  · apply base_read; simp [Linear.eval,number]
  · apply base_read; simp [Linear.eval,number]
  · intro i; simp [Reg.val,Linear.eval,Reg.bit,parity]

def finishFor (p q e : Nat) := finish (recipe p 255) (start q e)

def checkFor (body : ChipBody) (p q e : Nat) (xs : Bus) : Bool :=
  let s := finishFor p q e
  checkOps body (recipe p 255) (start q e) 255 &&
    decide ((lastReg s).coeff=⟨p,1⟩ ∧ (lastReg s).pins.size=510) &&
    (List.range 510).all (fun i => gateAt body (s.gate+i) [0] (bit xs i ++ (lastReg s).bit i) []) &&
    Canonical.check body (s.gate+510) (q+255) s.pin p

theorem member (ops : List Op) (s : Cursor) (h : 0 < s.regs.size) :
    lastReg (finish ops s) ∈ (finish ops s).regs := by
  induction ops generalizing s with
  | nil => simp only [finish,List.foldl_nil,lastReg,Array.back!,getElem!_pos s.regs (s.regs.size-1) (by omega),Array.getElem_mem]
  | cons o ops ih => exact ih _ (by simp [Cursor.next])

attribute [local irreducible] recipe

theorem soundFor {body : ChipBody} {p q e : Nat} {xs : Bus} (ok : checkFor body p q e xs)
    (pos : 0<p) (small : p≤2^255)
    {w : Nat → Bool} (sat : body.LocalHolds w) (one : w 0=true) :
    number w q = wide w xs / p ∧ number w (q+255) = wide w xs % p := by
  obtain ⟨⟨⟨ops,coeff⟩,equal⟩,canon⟩ := (Bool.and_eq_true_iff.mp ok).imp_left
    (fun h => (Bool.and_eq_true_iff.mp h).imp_left Bool.and_eq_true_iff.mp)
  obtain ⟨coeff,length⟩ := of_decide_eq_true coeff
  let s := finishFor p q e
  have holds := valid_finish sat one (decode w (consecutive q) 255).isLt
    (decode w (consecutive (q+255)) 255).isLt _ _ (validStart w q e) ops _ (member _ _ (show 0<3 by decide))
  change Denotes (lastReg s) w (number w q) (number w (q+255)) at holds
  have v : (lastReg s).val (number w q) (number w (q+255)) = p*number w q+number w (q+255) := by
    simp [Reg.val,show (lastReg s).coeff=⟨p,1⟩ from coeff,Linear.eval]
  have exactSum : wide w xs = p*number w q+number w (q+255) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [←v,←holds i,wide,BitVec.testBit_toNat]
    by_cases hi : i<510
    · rw [decode_bit _ _ hi]
      have h := gateAt_sound (List.all_eq_true.mp equal i (List.mem_range.mpr hi)) sat
      simpa [parity,parity_append,one] using h
    · have size : (lastReg s).pins.size=510 := length
      rw [BitVec.getLsbD_of_ge _ _ (by omega),Reg.outside _ _ (by omega)]
  have hr := Canonical.sound sat one small canon
  change number w (q+255)<p at hr
  rw [exactSum,Nat.mul_add_div pos,Nat.div_eq_of_lt hr,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hr]
  exact ⟨rfl,rfl⟩

def finishAt (q e : Nat) := finishFor Pallas.modulus q e

def check (body : ChipBody) (q e : Nat) (xs : Bus) := checkFor body Pallas.modulus q e xs

theorem sound {body : ChipBody} {q e : Nat} {xs : Bus} (ok : check body q e xs)
    {w : Nat → Bool} (sat : body.LocalHolds w) (one : w 0=true) :
    number w q = wide w xs / Pallas.modulus ∧ number w (q+255) = wide w xs % Pallas.modulus :=
  soundFor ok (by decide) (by decide) sat one

structure Site where
  q : Nat
  gate : Nat
  dividend : Bus

def locate (chip : ChipDef) : Option Site := do
  let #[(q,r,data)] := chip.steps.filterMap (fun
    | .divRemConst q r 255 p xs => if p==Pallas.modulus then some (q,r,xs) else none
    | _ => none) | none
  guard (r==q+255 && data.size == 510 && chip.output == Array.ofFn (fun i : Fin 255 => #[r+i.val]))
  for e in [:64*chip.body.packets] do
    if chip.body.localB.pins e == #[q,q+1,q+510] then
      if check chip.body q e data then return ⟨q,e,data⟩
  none
end Ironwood.R1CS.Circuit.JoinSplit.BinaryReduction
