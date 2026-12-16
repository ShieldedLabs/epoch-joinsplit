import Proofs.Curve.VariableBase.Additions

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV
open PointFrame PositionalPorts PoseidonProof RecoveryJoinSplit RecoveryBlake2 CompiledWitness
open RecoveryJoinSplit.PallasGroup (G forget lift forget_add)
open RecoveryJoinSplit.PallasGroup.ScalarSplit (image combine)
local instance : NeZero baseModulus := ⟨by decide⟩
local instance : Fact baseModulus.Prime := ⟨Tangent.basePrime⟩
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local irreducible] Orchard.parameters keys Point.scale

def sources (j : Nat) : Coords × Coords × Nat :=
  match j with
  | 0 => (.word 1,⟨4087,256⟩,3321)
  | 1 => (.word 1,⟨4087,5363⟩,3321)
  | 2 => (⟨766,3832⟩,⟨4342,3832⟩,1788)
  | 3 => (⟨766,3832⟩,⟨4342,6894⟩,1788)
  | 12 => (.word 112013,.word 113798,112523)
  | _ => let i := Fin.ofNat 8 (j-4)
         (Four.left i,Four.right i,Four.cache i)

def selections (b : ChipBody) := Four.lx.check b 16380 && Four.ly.check b 16635 &&
  Four.lxx.check b 16890 && Four.rx.check b 18675 && Four.ry.check b 18930

def Operands (w : Nat → Bool) (j : Nat) (args : G × G) :=
  (sources j).1.Holds w args.1 ∧ (sources j).2.1.Holds w args.2 ∧
  Reads w (sources j).2.2 (XX args.1) ∧ PointAt w (addressPin j) (forget (args.1+args.2))

theorem Header.negative {p q z} (s : Header p q z) : (Coords.mk 766 3832).Holds z (-q) :=
  ⟨show Reads z 766 (X (-q)) by rw [negX];exact s.hint.reads.1,s.ny⟩

theorem Header.endo {p q z} (s : Header p q z) : (Coords.mk 4087 256).Holds z (image p) :=
  ⟨s.fp,show Reads z 256 (Y (image p)) by rw [endoY];exact s.base.reads.2⟩

theorem Header.endoNeg {p q z} (s : Header p q z) : (Coords.mk 4342 3832).Holds z (image (-q)) :=
  ⟨s.fn,show Reads z 3832 (Y (image (-q))) by rw [endoY];exact s.ny⟩

theorem Header.tableArgs {p q z} (s : Header p q z) (i : Fin 8) :
    let args := argsFor p (-q) z (4+i.val)
    (Four.left i).Holds z args.1 ∧ (Four.right i).Holds z args.2 ∧ Reads z (Four.cache i) (XX args.1) := by
  have nbp : (Coords.mk 6128 8425).Holds z (-(plus (-q))) :=
    ⟨show Reads z 6128 (X (-(plus (-q)))) by rw [negX];exact s.bp.1,s.nbpy⟩
  have nbm : (Coords.mk 7149 8936).Holds z (-(minus (-q))) :=
    ⟨show Reads z 7149 (X (-(minus (-q)))) by rw [negX];exact s.bm.1,s.nbmy⟩
  unfold plus at nbp
  unfold minus at nbm
  simp only [neg_add, neg_neg] at nbp nbm
  fin_cases i <;> norm_num [argsFor,FourWindows.sign,combine,Nat.testBit,Four.left,Four.right,Four.cache]
  · exact ⟨s.am,nbp,s.amSq⟩
  · exact ⟨s.am,nbm,s.amSq⟩
  · exact ⟨s.am,s.bm,s.amSq⟩
  · exact ⟨s.am,s.bp,s.amSq⟩
  · exact ⟨s.ap,nbp,s.apSq⟩
  · exact ⟨s.ap,nbm,s.apSq⟩
  · exact ⟨s.ap,s.bm,s.apSq⟩
  · exact ⟨s.ap,s.bp,s.apSq⟩

theorem Complete.operands {b d w v p z split digit} (r : Complete b d w v p z split digit)
    (ok : selections b) (j : Nat) (hj : j<13) :
    Operands z j (argsFor p (-((natAt w 511:Int) • p)) z j) := by
  let q := (natAt w 511:Int) • p
  have s : Header p q z := r.entries.1
  have sq : Reads z 1788 (XX (-q)) := by rw [XX,negX];exact s.square
  by_cases last : j=12
  · subst j
    simp only [selections,Bool.and_eq_true,and_assoc] at ok
    obtain ⟨a,c,e,f,g⟩ := ok
    exact ⟨⟨Four.PickWord.read a r.sat p X rfl s.base.reads.1 s.fp s.ap.1,
      Four.PickWord.read c r.sat p Y rfl s.base.reads.2 s.endo.2 s.ap.2⟩,
      ⟨Four.PickWord.read f r.sat (-q) X rfl s.negative.1 s.fn s.bp.1,
       Four.PickWord.read g r.sat (-q) Y rfl s.ny s.endoNeg.2 s.bp.2⟩,
      Four.PickWord.read e r.sat p XX (mul_zero _) s.pp r.imageSq s.apSq,r.result⟩
  by_cases early : j<4
  · interval_cases j
    · exact ⟨s.base.reads,s.endo,s.pp,Coords.consecutive.mp s.ap⟩
    · have x : Reads z 4087 (X (-image p)) := by rw [negX];exact s.fp
      exact ⟨s.base.reads,⟨x,s.nfpy⟩,s.pp,Coords.consecutive.mp s.am⟩
    · exact ⟨s.negative,s.endoNeg,sq,Coords.consecutive.mp s.bp⟩
    · have x : Reads z 4342 (X (-image (-q))) := by rw [negX];exact s.fn
      exact ⟨s.negative,⟨x,s.nfny⟩,sq,Coords.consecutive.mp s.bm⟩
  obtain ⟨i,rfl⟩ : ∃ i : Fin 8, j=4+i.val := ⟨⟨j-4,by omega⟩,by simp;omega⟩
  have addr : sources (4+i.val)=(Four.left i,Four.right i,Four.cache i) ∧
      addressPin (4+i.val)=offset i.val := by fin_cases i <;> exact ⟨rfl,rfl⟩
  unfold Operands
  rw [addr.1,addr.2]
  obtain ⟨l,m,n⟩ := s.tableArgs i
  refine ⟨l,m,n,?_⟩
  simp only [argsFor,ite_eq_right (show ¬4+i.val=0 by omega),ite_eq_right (show ¬4+i.val=1 by omega),
    ite_eq_right (show ¬4+i.val=2 by omega),ite_eq_right (show ¬4+i.val=3 by omega),
    ite_eq_right (show ¬4+i.val=12 by omega),Nat.add_sub_cancel_left]
  exact Coords.consecutive.mp (r.entries.2 i i.isLt).point

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV
