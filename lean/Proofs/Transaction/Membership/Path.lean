import Proofs.Transaction.Membership.TreePorts
import Proofs.Transaction.Root.Wiring
import Spec.RecoveryJoinSplit

/-! The emitted Recovery path frame selects the two children of each hash
by a direction bit. Its final equality is enabled by a nonzero note amount. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.Path
open HashBased

def node (level : Nat) := 897 + 768*level
def sibling (level : Nat) := node level + 256
def left (level : Nat) := node level + 512
def direction (level : Nat) := 831 + level

private def gate (b : ChipBody) (e : Nat) (a v c : Array Nat) : Bool :=
  decide (e < 64*b.packets ∧ b.localA.pins e = a ∧ b.localB.pins e = v ∧ b.localC.pins e = c)

private def parity (w : Nat → Bool) (a : Array Nat) := a.foldl (fun acc i => acc ^^ w i) false

private theorem gate_sound {b : ChipBody} {w : Nat → Bool} (sat : b.LocalHolds w)
    {e a v c} (ok : gate b e a v c) : (parity w a && parity w v) = parity w c := by
  obtain ⟨bound,ha,hv,hc⟩ := of_decide_eq_true ok
  have h := sat ⟨e,bound⟩
  change (parity w (b.localA.pins e) && parity w (b.localB.pins e)) = parity w (b.localC.pins e) at h
  rwa [ha,hv,hc] at h

def checkSwaps (b : ChipBody) : Bool :=
  (List.range 32).all fun j => (List.range 256).all fun k =>
    gate b (256*j+k) #[direction j] #[node j+k,sibling j+k] #[node j+k,left j+k]

theorem swap_sound {b : ChipBody} {w : Nat → Bool} (sat : b.LocalHolds w) (ok : checkSwaps b)
    (j : Fin 32) (k : Fin 256) :
    w (left j.val+k.val) = (if w (direction j.val) then w (sibling j.val+k.val) else w (node j.val+k.val)) ∧
    (w (node j.val+k.val) ^^ w (sibling j.val+k.val) ^^ w (left j.val+k.val)) =
      (if w (direction j.val) then w (node j.val+k.val) else w (sibling j.val+k.val)) := by
  have h := gate_sound sat (List.all_eq_true.mp
    (List.all_eq_true.mp ok _ (List.mem_range.mpr j.isLt)) _ (List.mem_range.mpr k.isLt))
  change ((false ^^ _) && ((false ^^ _) ^^ _)) = ((false ^^ _) ^^ _) at h
  simp only [Bool.false_xor] at h
  change (w (direction j.val) && (w (node j.val+k.val) ^^ w (sibling j.val+k.val))) =
    (w (node j.val+k.val) ^^ w (left j.val+k.val)) at h
  revert h
  cases w (direction j.val) <;> cases w (node j.val+k.val) <;>
    cases w (sibling j.val+k.val) <;> cases w (left j.val+k.val) <;> decide

private def treePin (h i : Nat) := 25793 - 2^(7-h) + i
private def treeWire (h i : Nat) : Array Nat :=
  if h = 0 then #[0,511+i] else #[treePin h i]

private def checkTree (b : ChipBody) : Bool :=
  (List.range 6).all fun h => (List.range (2^(5-h))).all fun i =>
    gate b (8192 + 64 - 2^(6-h) + i) (treeWire h (2*i)) (treeWire h (2*i+1)) (treeWire (h+1) i)

def checkGuard (b : ChipBody) : Bool :=
  checkTree b && (List.range 256).all fun k =>
    gate b (8255+k) #[0,25791] #[575+k,node 32+k] #[]

private theorem zeroBelow {b : ChipBody} {w : Nat → Bool} (sat : b.LocalHolds w)
    (unit : w 0 = true) (ok : checkTree b) (h : Nat) (height : h ≤ 6) (i : Nat)
    (idx : i < 2^(6-h)) (enabled : parity w (treeWire h i) = true) :
    ∀ k < 2^h, w (511+2^h*i+k) = false := by
  induction h generalizing i with
  | zero =>
    intro k hk
    have : k = 0 := by simpa using hk
    subst k
    change ((false ^^ w 0) ^^ w (511+i)) = true at enabled
    simpa [unit] using enabled
  | succ h ih =>
    have h6 : h < 6 := by omega
    have ix : i < 2^(5-h) := by rwa [show 5-h = 6-(h+1) by omega]
    have g := gate_sound sat (List.all_eq_true.mp
      (List.all_eq_true.mp ok h (List.mem_range.mpr h6)) i (List.mem_range.mpr ix))
    have children := Bool.and_eq_true_iff.mp (g.trans enabled)
    have count : 2^(6-h) = 2^(5-h)*2 := by rw [show 6-h = 5-h+1 by omega,pow_succ]
    intro k hk
    rw [pow_succ] at hk ⊢
    by_cases low : k < 2^h
    · have child := ih (by omega) (2*i) (by omega) children.1 k low
      simpa only [Nat.mul_assoc] using child
    · have child := ih (by omega) (2*i+1) (by omega) children.2 (k-2^h) (by omega)
      rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc] at child
      have addr : 511 + (2^h*2*i + 2^h) + (k-2^h) = 511+2^h*2*i+k := by omega
      rwa [addr] at child

/-- At zero value membership is optional. At every other value all 256
returned root bits must equal the supplied anchor. -/
theorem guard_sound {b : ChipBody} {w : Nat → Bool} (sat : b.LocalHolds w)
    (unit : w 0 = true) (ok : checkGuard b) :
    (∀ k : Fin 64, w (511+k.val) = false) ∨ (∀ k : Fin 256, w (node 32+k.val) = w (575+k.val)) := by
  obtain ⟨tree,guards⟩ := Bool.and_eq_true_iff.mp ok
  cases h : w 25791 with
  | true =>
    left
    have top : parity w (treeWire 6 0) = true := by
      change (false ^^ w 25791) = true
      simpa using h
    exact fun k => zeroBelow sat unit tree 6 (by decide) 0 (by decide) top k.val k.isLt
  | false =>
    right
    intro k
    have eq := gate_sound sat (List.all_eq_true.mp guards k.val (List.mem_range.mpr k.isLt))
    change (((false ^^ w 0) ^^ w 25791) && ((false ^^ _) ^^ _)) = false at eq
    change (((false ^^ w 0) ^^ w 25791) && ((false ^^ w (575+k.val)) ^^ w (node 32+k.val))) = false at eq
    exact (by simpa [unit,h] using eq : w (575+k.val) = w (node 32+k.val)).symm

end Ironwood.R1CS.Circuit.JoinSplit.Path
