import Proofs.Hash.Sinsemilla.Sequential.Batch
import Proofs.Transaction.Notes.PrfCopies

/-! Both directions of the hash proof use the same connections. The checker
resolves each bit against the packed copy lanes once. The extraction proof
reads those lanes, and the construction proof shows that their parity is zero. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
open PoseidonProof RecoveryBlake2 TransferHash ParameterCheck

inductive Node (m : Message)
  | caller
  | child (j : Job m)

abbrev Pin (m : Message) := Node m × Nat
abbrev Test (m : Message) := Pin m → Option (Pin m) → Prop

namespace Wiring
variable {m : Message} (R : Test m)

def digit (j : Job m) (i : Nat) :=
  ∀ k : Fin 10, R (.child j,1+k.val)
    (if 10*i+k.val < m.width then some (.caller,m.pin (10*i+k.val)) else none)

def bus (n : Nat) (a : Node m) (x : Nat) (b : Node m) (y : Nat) :=
  ∀ k : Fin n, R (b,y+k.val) (some (a,x+k.val))

def product (i : Offset m) (part : Part) (operand result : Nat) :=
  let parent := Node.child (some (i,Part.add))
  let child := Node.child (some (i,part))
  bus R 255 parent 3315 child 1 ∧ bus R 255 parent operand child 256 ∧ bus R 255 child 766 parent result

end Wiring

open Wiring
variable {C : ChipCircuit} {m : Message}

def Wiring (f : Family C) (m : Message) (out : Nat) (R : Test m) :=
  digit R none 0 ∧
  (∀ i : Offset m,
    let prev : Fin m.count := ⟨i.val,by omega⟩
    let add := Node.child (some (i,Part.add))
    digit R (some (i,.low)) (i.val+1) ∧
    digit R (some (i,.high)) (i.val+1) ∧
    bus R 510 (.child (source m prev)) (sourcePin f m prev) add 1 ∧
    bus R 510 (.child (some (i,.low))) (f.tables.positions (position i).castSucc).pin add 511 ∧
    bus R 510 (.child (some (i,.high))) (f.tables.positions (position i).succ).pin add 1021 ∧
    product R i .denominator 3060 3826 ∧ product R i .difference 30014 30269) ∧
  bus R 510 (.child (source m (last m))) (sourcePin f m (last m)) .caller out

theorem Wiring.zip {f : Family C} {out} {P Q R : Test m}
    (p : Wiring f m out P) (q : Wiring f m out Q)
    (apply : ∀ a b, P a b → Q a b → R a b) : Wiring f m out R := by
  have join {n x y a b} (h : bus P n a x b y) (g : bus Q n a x b y) :
      bus R n a x b y := fun k => apply _ _ (h k) (g k)
  have mul {i part x y} (h : product P i part x y) (g : product Q i part x y) :
      product R i part x y := ⟨join h.1 g.1, join h.2.1 g.2.1, join h.2.2 g.2.2⟩
  refine ⟨fun k => apply _ _ (p.1 k) (q.1 k),fun i => ?_,join p.2.2 q.2.2⟩
  obtain ⟨l,h,a,b,c,d,e⟩ := p.2.1 i
  obtain ⟨l',h',a',b',c',d',e'⟩ := q.2.1 i
  exact ⟨fun k => apply _ _ (l k) (l' k),fun k => apply _ _ (h k) (h' k),
    join a a',join b b',join c c',mul d d',mul e e'⟩

def bit (w : Nat → Bool) (v : HashValues m) : Pin m → Bool
  | (.caller,k) => w k
  | (.child j,k) => v j k

def agrees (w : Nat → Bool) (v : HashValues m) : Test m :=
  fun dst src => bit w v dst = src.elim false (bit w v)

theorem digit_iff {w} {v : HashValues m} {j i} :
    digit (agrees w v) j i ↔ PositionalLookup.Inputs (v j) (m.digit w i) := by
  simp only [digit,agrees,PositionalLookup.Inputs,Message.digit,chunkDigitBit,bit]
  apply forall_congr'
  intro k
  rw [chunkBit _ _ _ _ k.isLt]
  simp [Message.bit,bit,apply_ite (fun o => Option.elim o false (bit w v))]

private theorem productWires {f : Family C} {w} {v : HashValues m} {i part arg out}
    (h : ChordFrame.ProductConnection f.multiplier.chip false (v (some (i,.add)))
      3315 arg out (v (some (i,part)))) :
    product (agrees w v) i part arg out := by
  refine ⟨h.left,h.right rfl,fun k => ?_⟩
  have e := (h.output k).symm
  simp [f.multiplier.write.output,k.isLt,PackedAdder.parity] at e
  exact e

theorem Built.wiring {f : Family C} {w v out} (h : Built f m w v)
    (ret : Copies (v (source m (last m))) (sourcePin f m (last m)) w out) :
    Wiring f m out (agrees w v) := by
  refine ⟨digit_iff.mpr h.start.2.1,fun i => ?_,fun k => (ret k).symm⟩
  have s := h.step i
  exact ⟨digit_iff.mpr s.low.2.1,digit_iff.mpr s.high.2.1,
    fun k => (h.link i k).symm,fun k => (s.second k).symm,fun k => (s.double k).symm,
    productWires (f:=f) s.mul,productWires (f:=f) s.sub⟩

namespace Batch

def parent (key note : ChipGroup) (q : TransferHash) : Invocation :=
  ⟨if q = .key then key else note,index q⟩

variable (b : Batch C) (key note : ChipGroup) (q : TransferHash)

def frameAt : Node (Shape q) → Invocation
  | .caller => parent key note q
  | .child j => b.loc ⟨q,j⟩

def ref (p : Pin (Shape q)) :=
  let a := b.frameAt key note q p.1
  a.group.pinRef a.index p.2

def refs (s : Option (Pin (Shape q))) : Refs := s.elim [] fun p => [b.ref key note q p]

def fits (p : Pin (Shape q)) := p.2 ≤ 64*(b.frameAt key note q p.1).group.body.usedWords

def checked : Test (Shape q) := fun d s =>
  b.fits key note q d ∧ s.elim True (b.fits key note q) ∧
    bound C b.family.ix (b.ref key note q d) (b.refs key note q s)

def Checked := Wiring b.family (Shape q) (resultPin q) (b.checked key note q)

instance (d s) : Decidable (b.checked key note q d s) := by
  cases s <;> simp only [checked,fits,Option.elim] <;> infer_instance

instance : Decidable (b.Checked key note q) := by
  unfold Checked Wiring digit product bus
  infer_instance

def checkWiring? : Option (PLift (∀ q, b.Checked key note q)) :=
  if h : TransferHash.all.all (fun q => decide (b.Checked key note q)) then
    some ⟨fun q => of_decide_eq_true (List.all_eq_true.mp h q (everyHash q))⟩
  else none

def Wires (W : Witness C.numWords) :=
  Wiring b.family (Shape q) (resultPin q) fun d s =>
    Path.ZeroLane W (b.family.ix (equation (b.ref key note q d) (b.refs key note q s)))

def pins (W : Witness C.numWords) (n : Node (Shape q)) :=
  let a := b.frameAt key note q n
  a.group.pinVal W a.index

theorem read {pub W} (sat : C.Satisfies pub W) (h : b.Checked key note q) :
    Wiring b.family (Shape q) (resultPin q)
      (agrees (b.pins key note q W .caller) (fun j => b.pins key note q W (.child j))) := by
  refine Wiring.zip h h fun d s ok _ => ?_
  have e := bound_sound sat ok.2.2
  rcases d with ⟨_|j,k⟩ <;> rcases s with _|⟨_|i,l⟩ <;>
    simpa only [agrees,bit,refs,ref,Option.elim,pins,ChipGroup.pinVal,eval,Bool.xor_false] using e

theorem place {W v} (h : b.Checked key note q) (packed : b.Written v W)
    (eqs : Wiring b.family (Shape q) (resultPin q) (agrees (b.pins key note q W .caller) (v q))) :
    b.Wires key note q W := by
  have eq (p : Pin (Shape q)) (hp : b.fits key note q p) :
      let r := b.ref key note q p
      W.bit r.word r.bit = bit (b.pins key note q W .caller) (v q) p := by
    rcases p with ⟨_|j,k⟩
    · rfl
    · exact packed ⟨q,j⟩ k hp
  refine Wiring.zip h eqs fun d s ok same => NoteParent.copied ok.2.2 ?_
  rw [eq d ok.1,same]
  cases s with
  | none => rfl
  | some p => simpa only [Option.elim,refs,eval,Bool.xor_false] using (eq p ok.2.1).symm

end Batch
end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
