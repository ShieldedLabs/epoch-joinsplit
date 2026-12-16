import Proofs.Arithmetic.Residues.Leaf.Compress
import Proofs.Arithmetic.Residues.Split

/-! A wide Mersenne reduction takes chunks of the original contiguous input,
combines them in the production balanced compressor tree, and checks the
final two words by their end-around carry. All intermediate pins are private. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueFold
open PackedAdder ResidueCompress

abbrev BusWord := ResidueCompress.Word

abbrev Cursor := Nat × Nat -- gate, fresh pin

def total (k : Nat) (w : Nat → Bool) (xs : List BusWord) := (xs.map (read w · k)).sum

def layer (body : ChipBody) (k : Nat) (st : Cursor) : List BusWord → Option (Cursor × List BusWord)
  | x::y::z::rest => do
    let t := plan st.2 k x y z
    guard (check t body st.1 st.2 k x y z)
    let (next,ws) ← layer body k (st.1+t.cost,st.2+t.cost) rest
    return (next,sum k x y z :: rotated t st.2 k x y z :: ws)
  | xs => some (st,xs)

theorem layer_sound {body : ChipBody} {k : Nat} (hk : 0 < k) {w : Nat → Bool} (one : w 0 = true)
    (sat : body.LocalHolds w) (xs : List BusWord) (st : Cursor) {after : Cursor} {ys : List BusWord}
    (ok : layer body k st xs = some (after,ys)) : Nat.ModEq (2^k-1) (total k w xs) (total k w ys) := by
  match xs with
  | [] | [_] | [_,_] =>
    simp only [layer,Option.some.injEq,Prod.mk.injEq] at ok
    cases ok.2
    exact Nat.ModEq.rfl
  | x::y::z::rest =>
    let t := plan st.2 k x y z
    by_cases gates : check t body st.1 st.2 k x y z
    · cases h : layer body k (st.1+t.cost,st.2+t.cost) rest with
      | none => simp [layer,t,gates,h] at ok
      | some pair =>
        obtain ⟨next,ws⟩ := pair
        have eqn : sum k x y z :: rotated t st.2 k x y z :: ws = ys := by
          simp only [layer,←show t = plan st.2 k x y z from rfl,gates,guard_true,pure_bind,h] at ok
          exact (Prod.mk.inj (Option.some.inj ok)).2
        subst ys
        have small := ResidueCompress.sound gates hk one sat
        have more := layer_sound hk one sat rest _ h
        simpa [total,Nat.add_assoc] using small.add more
    · simp [layer,←show t = plan st.2 k x y z from rfl,gates] at ok
termination_by xs.length

def cascade (body : ChipBody) (k r : Nat) : Nat → Cursor → List BusWord → Bool
  | 0, _, _ => false
  | fuel+1, st, xs => match xs with
    | [x,y] => ResidueCarry.checked body st.1 k false (bit x) (bit y) (consecutive r)
    | _ => match layer body k st xs with
      | none => false
      | some (after,ys) => cascade body k r fuel after ys

private theorem terminal {body : ChipBody} {e k r : Nat} {x y : BusWord} (hk : 0 < k)
    (ok : ResidueCarry.checked body e k false (bit x) (bit y) (consecutive r))
    {w : Nat → Bool} (one : w 0 = true) (sat : body.LocalHolds w) :
    Nat.ModEq (2^k-1) (total k w [x,y]) (ResidueSplit.word w r k) := by
  have gates (i : Nat) (hi : i < k) : HoldsAt body w (e+i) := by
    have h := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
    simp only [gateAt,Bool.and_eq_true,decide_eq_true_eq] at h
    exact sat ⟨e+i,h.1.1.1⟩
  obtain ⟨c,eqn⟩ := (ResidueCarry.packed_iff ok hk w one).mp gates
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,ResidueCompress.read,ResidueSplit.word]
  simp only [ResidueCarry.flip,Bool.false_xor] at eqn
  cases c with
  | false => simpa [Nat.ModEq] using congrArg (· % (2^k-1)) eqn
  | true =>
    simp only [Bool.toNat_true,Nat.mul_one] at eqn
    have pos := Nat.two_pow_pos k
    rw [show (decode w (bit x) k).toNat+(decode w (bit y) k).toNat =
      (decode w (consecutive r) k).toNat + (2^k-1) by omega]
    exact (Nat.modEq_add_modulus_iff.mpr Nat.ModEq.rfl).symm

theorem cascade_sound {body : ChipBody} {k r : Nat} (hk : 0 < k) {w : Nat → Bool}
    (one : w 0 = true) (sat : body.LocalHolds w) (fuel : Nat) (st : Cursor) (xs : List BusWord)
    (ok : cascade body k r fuel st xs) :
    Nat.ModEq (2^k-1) (total k w xs) (ResidueSplit.word w r k) := by
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    simp only [cascade] at ok
    split at ok
    · exact terminal hk ok one sat
    · split at ok
      · contradiction
      · rename_i after ys h
        exact (layer_sound hk one sat xs st h).trans (cascade_sound hk one sat fuel after ys ok)
termination_by fuel

end Ironwood.R1CS.Circuit.JoinSplit.ResidueFold
