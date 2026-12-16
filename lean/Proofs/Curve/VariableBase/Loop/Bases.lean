import Proofs.Curve.VariableBase.Loop.Ops
import Proofs.Curve.VariableBase.Table

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Four
open PointFrame PositionalPorts PoseidonProof
open RecoveryJoinSplit.PallasGroup (G forget forget_add)
open RecoveryJoinSplit.PallasGroup.ScalarSplit (combine image)
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
set_option maxRecDepth 8192
attribute [local irreducible] Canonical.value Coords.Holds PointAt

def negateAt (b : ChipBody) (src : Coords) (dst : Nat) : Option (PLift (∀ w, b.LocalHolds w → w 0=true →
    ∀ p : G, src.Holds w p → (negated src dst).Holds w (-p))) := do
  let cert ← negGate? b src.y dst
  return ⟨fun _ sat unit _ h => negate (s:=src) (dst:=dst) (e:=cert.val) (raw:=dst-256) sat unit cert.prop h⟩

def squareAt {C} (o : Ops C) (g : ChipGroup) (inv src out : Nat) : Option (PLift
    (Global C fun W => ∀ a : G, PointAt (g.pinVal W inv) src (forget a) → SquareAt (g.pinVal W inv) out (forget a))) := do
  let leaf ← fieldWitness? o.ix g inv (o.uses inv) (squareCall src out) o.sq
  return ⟨fun sat layout _ h => coordinateSquare sat layout leaf h⟩

def endoAt {C} (o : Ops C) (g : ChipGroup) (inv : Nat) (src : Coords) (dst : Nat) : Option (PLift
    (Global C fun W => ∀ p : G, src.Holds (g.pinVal W inv) p → (Coords.mk dst src.y).Holds (g.pinVal W inv) (image p))) := do
  let leaf ← fieldWitness? o.ix g inv (o.uses inv) (zetaCall src.x dst) o.mul
  return ⟨fun sat layout _ h => endo (s:=src) sat layout leaf h⟩

structure Seeds (w : Nat → Bool) (p n : G) : Prop where
  pRead : (Coords.word 1).Holds w p
  nRead : (Coords.mk 766 3832).Holds w n
  fp : (Coords.mk 4087 256).Holds w (image p)
  fn : (Coords.mk 4342 3832).Holds w (image n)
  ap : (Coords.word 4597).Holds w (p+image p)
  am : (Coords.word 5618).Holds w (p+ -image p)
  bp : (Coords.word 6128).Holds w (n+image n)
  bm : (Coords.word 7149).Holds w (n+ -image n)
  nbp : (Coords.mk 6128 8425).Holds w (-(n+image n))
  nbm : (Coords.mk 7149 8936).Holds w (-(n+ -image n))
  pp : SquareAt w 3321 (forget p)
  apSq : SquareAt w 7659 (forget (p+image p))
  amSq : SquareAt w 7914 (forget (p+ -image p))

def seeds {C} (o : Ops C) (g : GroupMember C) (inv : Nat) : Option (PLift (Global C fun W =>
    ∀ p q : G, PointAt (g.group.pinVal W inv) 1 (forget p) → PointAt (g.group.pinVal W inv) 766 (forget q) →
      Seeds (g.group.pinVal W inv) p (-q))) := do
  let b := g.group.body
  let invQ ← negateAt b (.word 766) 3832
  let ee ← endoAt o g.group inv (.word 1) 4087
  let nn ← endoAt o g.group inv ⟨766,3832⟩ 4342
  let negP ← negateAt b ⟨4087,256⟩ 5363
  let negN ← negateAt b ⟨4342,3832⟩ 6894
  let pp ← squareAt o g.group inv 1 3321
  let qq ← squareAt o g.group inv 766 1788
  let ap ← add o g.group inv (.word 1) ⟨4087,256⟩ 3321 4597
  let am ← add o g.group inv (.word 1) ⟨4087,5363⟩ 3321 5618
  let bp ← add o g.group inv ⟨766,3832⟩ ⟨4342,3832⟩ 1788 6128
  let bm ← add o g.group inv ⟨766,3832⟩ ⟨4342,6894⟩ 1788 7149
  let ap2 ← squareAt o g.group inv 4597 7659
  let am2 ← squareAt o g.group inv 5618 7914
  let nbp ← negateAt b (.word 6128) 8425
  let nbm ← negateAt b (.word 7149) 8936
  if hi : inv<g.group.invocations then
    return ⟨by
      intro pub W sat layout p q src other
      have gates := C.frameHolds_of_checkedPlacement layout sat g.member hi
      have unit := sat.1.2.2.1
      have p0 := Coords.consecutive.mpr src
      have q0 := invQ.down _ gates unit q (Coords.consecutive.mpr other)
      have fp := ee.down sat layout p p0
      have fnn := nn.down sat layout (-q) q0
      have xp := pp.down sat layout p src
      have xq := qq.down sat layout q other
      have xn : SquareAt (g.group.pinVal W inv) 1788 (forget (-q)) := by
        unfold SquareAt;rw [coordsNeg];exact xq
      have a := ap.down sat layout _ _ p0 fp xp
      have d := am.down sat layout _ _ p0 (negP.down _ gates unit _ fp) xp
      have c := bp.down sat layout _ _ q0 fnn xn
      have e := bm.down sat layout _ _ q0 (negN.down _ gates unit _ fnn) xn
      exact ⟨p0,q0,fp,fnn,Coords.consecutive.mpr a,Coords.consecutive.mpr d,Coords.consecutive.mpr c,Coords.consecutive.mpr e,
        nbp.down _ gates unit _ (Coords.consecutive.mpr c),nbm.down _ gates unit _ (Coords.consecutive.mpr e),xp,
        ap2.down sat layout _ a,am2.down sat layout _ d⟩⟩
  else none

def left (i : Fin 8) := Coords.word (if i.val<4 then 5618 else 4597)
def cache (i : Fin 8) := if i.val<4 then 7914 else 7659
def right (i : Fin 8) : Coords := match i.val%4 with
  | 0 => ⟨6128,8425⟩ | 1 => ⟨7149,8936⟩ | 2 => .word 7149 | _ => .word 6128

theorem pair (w : Nat → Bool) (p n : G) (s : Seeds w p n) (i : Fin 8) :
    ∃ a b : G, (left i).Holds w a ∧ (right i).Holds w b ∧ SquareAt w (cache i) (forget a) ∧
      a+b=FourWindows.entry p n i := by
  fin_cases i
  · refine ⟨_,_,s.am,s.nbp,s.amSq,?_⟩
    norm_num [FourWindows.entry,FourWindows.sign,combine,Nat.testBit]; abel
  · refine ⟨_,_,s.am,s.nbm,s.amSq,?_⟩
    norm_num [FourWindows.entry,FourWindows.sign,combine,Nat.testBit]; abel
  · refine ⟨_,_,s.am,s.bm,s.amSq,?_⟩
    norm_num [FourWindows.entry,FourWindows.sign,combine,Nat.testBit]
  · refine ⟨_,_,s.am,s.bp,s.amSq,?_⟩
    norm_num [FourWindows.entry,FourWindows.sign,combine,Nat.testBit]
  · refine ⟨_,_,s.ap,s.nbp,s.apSq,?_⟩
    norm_num [FourWindows.entry,FourWindows.sign,combine,Nat.testBit]; abel
  · refine ⟨_,_,s.ap,s.nbm,s.apSq,?_⟩
    norm_num [FourWindows.entry,FourWindows.sign,combine,Nat.testBit]; abel
  · refine ⟨_,_,s.ap,s.bm,s.apSq,?_⟩
    norm_num [FourWindows.entry,FourWindows.sign,combine,Nat.testBit]
  · refine ⟨_,_,s.ap,s.bp,s.apSq,?_⟩
    norm_num [FourWindows.entry,FourWindows.sign,combine,Nat.testBit]

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Four
