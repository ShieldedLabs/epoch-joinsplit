import Proofs.Hash.Sinsemilla.DomainEquivalence
import Proofs.Hash.Sinsemilla.Sequential.Wiring
import Proofs.Transaction.Notes.Export

namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
open ParameterCheck RecoveryJoinSplit.PallasGroup Wiring PointFrame PackedAdder
open PoseidonProof hiding F
open RecoveryJoinSplit.Orchard (parameters)
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩
attribute [local irreducible] RecoveryJoinSplit.Orchard.parameters
set_option maxRecDepth 8192

variable {C : ChipCircuit} {m : Message}

private theorem sameWord {a b : Nat → Bool} {i j : Nat}
    (h : ∀ k : Fin 255, a (i+k.val) = b (j+k.val)) : natAt a i = natAt b j := by
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simpa only [Canonical.value,decode_bit _ _ hk,consecutive,parity,Bool.xor_false] using h ⟨k,hk⟩

private theorem productRead {w} {v : HashValues m} {i part arg out}
    (h : product (agrees w v) i part arg out)
    {body : ChipBody} (spec : Arithmetic.mul.Spec body)
    (sat : body.LocalHolds (v (some (i,part)))) (one : v (some (i,part)) 0=true)
    (s d : F) (hs : Reads (v (some (i,.add))) 3315 s) (hd : Reads (v (some (i,.add))) arg d) :
    Reads (v (some (i,.add))) out (s*d) := by
  let a := v (some (i,.add))
  let b := v (some (i,part))
  have left : natAt b 1 = natAt a 3315 := sameWord h.1
  have right : natAt b 256 = natAt a arg := sameWord h.2.1
  have ret : natAt a out = natAt b 766 := sameWord h.2.2
  have eq := spec b sat one 0 (by decide)
  change natAt b 766 = ((natAt b 1 : F)*(natAt b 256 : F)).val at eq
  change natAt a 3315 = s.val at hs
  change natAt a arg = d.val at hd
  change natAt a out = (s*d).val
  rw [ret,eq,left,right,hs,hd,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

/-- A checked path through the batch gives every successive accumulator
and discharges the exceptional-point checks in the original specification. -/
private theorem through (f : Family C) (m : Message) (w : Nat → Bool) (v : HashValues m)
    (unit : ∀ j, v j 0=true) (gates : ∀ j, (owner f m j).group.body.LocalHolds (v j))
    {out} (links : Wiring f m out (agrees w v)) (n : Nat) (lt : n<m.count) :
    PointAt (v (source m ⟨n,lt⟩)) (sourcePin f m ⟨n,lt⟩) (forget (Domain.before m w (n+1))) ∧
      Valid m w (n+1) := by
  induction n with
  | zero =>
    constructor
    · have e : startPoint m.domain (m.digit w 0) = m.startPoint w := by cases m <;> rfl
      rw [Domain.start,←e]
      exact (f.tables.starts m.domain).read (gates none) (unit none) (digit_iff.mp links.1)
    · intro j bound
      rw [show j=0 by omega,Domain.before,Domain.prefixSum,add_zero,Domain.term,Nat.sub_zero]
      exact (show m.count-1+1=m.count by omega) ▸ startAllowed m (m.digit w 0) (m.count-1)
  | succ n ih =>
    let i : Offset m := ⟨n,by omega⟩
    let j := (position i).val
    let t := Domain.term m w (n+1)
    let p := Domain.before m w (n+1)
    let z := v (some (i,.add))
    obtain ⟨prior,safe⟩ := ih (by omega)
    obtain ⟨low,high,a,b,c,den,diff⟩ := links.2.1 i
    have lo := (f.tables.positions (position i).castSucc).read (gates (some (i,.low)))
      (unit _) (digit_iff.mp low)
    have hi := (f.tables.positions (position i).succ).read (gates (some (i,.high)))
      (unit _) (digit_iff.mp high)
    have eq : forget t = entryPoint j (m.digit w (n+1)) := by
      rw [Domain.termPoint,show m.count-1-(n+1)=j by simp [j,position,i];omega]
    have twice : forget (t+t)=entryPoint (j+1) (m.digit w (n+1)) := by
      rw [forget_add,eq,entryPoint,entryPoint,Function.iterate_succ_apply'];rfl
    have nz : t ≠ 0 := fun e => Domain.termFinite m w (n+1) (congrArg forget e)
    have prod : Products z := ⟨productRead den f.mul (gates (some (i,.denominator))) (unit _),
      productRead diff f.mul (gates (some (i,.difference))) (unit _)⟩
    have result := frameSound (w:=z) f.frame (unit _) (gates (some (i,.add))) prod nz
      (p:=p) (fun k => (a k).trans (prior k))
      (by rw [eq]; exact fun k => (b k).trans (lo k))
      (by rw [twice]; exact fun k => (c k).trans (hi k))
    constructor
    · rw [Domain.step m w (n+1)]
      exact result.2
    · intro k hk
      by_cases h : k < n+1
      · exact safe _ h
      · exact (show n+1=k by omega) ▸ result.1

open TransferHash

theorem Batch.sound (b : Batch C) {key note q} (h : b.Checked key note q) :
    Global C fun W =>
      let w := (parent key note q).group.pinVal W (index q)
      let val := RecoveryJoinSplit.sinsemillaHash parameters (Shape q).initial ((Shape q).bits w)
      PointAt w (resultPin q) val ∧
        RecoveryJoinSplit.Sequential.hash parameters (Shape q).initial ((Shape q).bits w) = some val := by
  intro pub W sat layout
  let m := Shape q
  let w := b.pins key note q W .caller
  let v := fun j => b.pins key note q W (.child j)
  have links := b.read key note q sat h
  have gates (j) : (owner b.family m j).group.body.LocalHolds (v j) :=
    C.frameHolds_of_checkedPlacement layout sat (owner b.family m j).member (b.active ⟨q,j⟩)
  have n : 0<m.count := by
    have p (a : Message) : 0<a.count := by cases a <;> simp [Message.count]
    exact p m
  have state := through b.family m w v (fun _ => sat.1.2.2.1) gates links _ (last m).isLt
  rw [show (last m).val+1=m.count by simp [last];omega] at state
  have partialHash := definedHash m w state.2
  have total := (RecoveryJoinSplit.Sequential.hash_value ..).mp
    (Option.isSome_iff_exists.mpr ⟨_,partialHash⟩)
  have result := state.1
  rw [Option.some.inj (partialHash.symm.trans total)] at result
  exact ⟨fun k => (links.2.2 k).trans (result k),total⟩

def Batch.asHash (b : Batch C) {key note q} (h : b.Checked key note q) : NoteInput.Hash C :=
  ⟨(parent key note q).group,index q,Shape q,resultPin q,fun sat place => (b.sound h sat place).1,
    fun sat place => Option.isSome_iff_exists.mpr ⟨_,(b.sound h sat place).2⟩⟩

end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
