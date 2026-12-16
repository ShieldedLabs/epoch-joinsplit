import Proofs.Curve.VariableBase.Loop.AddModel

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourAdd
open PackedAdder PointFrame PointSelectors PositionalPorts PoseidonProof
open DoubleAddFrame (readAtRange activeEq)
open RecoveryJoinSplit (Point)
open RecoveryJoinSplit.PointAddition (coordinates denominator numerator)
open RecoveryJoinSplit.DoubleAdd (inversePair)
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩
set_option maxRecDepth 8192
attribute [local irreducible] Canonical.value

structure Branch (w : Nat → Bool) (a b : Pair) : Prop where
  az : w 1529=decide (a.2=0)
  bz : w 1783=decide (b.2=0)
  same : w 2037=decide (a.1=b.1)
  vert : w 2293=decide (vertical a b)

theorem branches {w a b} (flags : Conditions w) (src : InputPoints w a b) : Branch w a b := by
  have az : w 1529=decide (a.2=0) := by simp only [flags.zeroA,zero src.y]
  have bz : w 1783=decide (b.2=0) := by simp only [flags.zeroT,zero src.v]
  have sx : w 2037=decide (a.1=b.1) := by simp only [flags.sameX,same src.x src.u]
  refine ⟨az,bz,sx,?_⟩
  simp only [flags.vert,bz,sx,same src.y src.v]
  by_cases z : b.2=0 <;> by_cases x : a.1=b.1 <;> by_cases y : a.2=b.2 <;>
    simp [vertical,inversePair,z,x,y]

structure First (w : Nat → Bool) (a b : Pair) (s : F) : Prop where
  slope : Reads w 4595 s
  square : Reads w 5872 (firstInput a b s*firstInput a b s)
  law : firstEquation a b s

def triple (x : F) := x+(x+x)

theorem firstSlope {body : ChipBody} {w : Nat → Bool} (sat : body.LocalHolds w) (one : w 0=true)
    {a b : Pair} (src : InputPoints w a b) (cache : Reads w 1021 (triple (b.1*b.1)))
    (flags : Conditions w) (br : Branch w a b) (g : firstGates body) (op : Products w) :
    ∃ s, First w a b s := by
  simp only [firstGates,Bool.and_eq_true,and_assoc] at g
  obtain ⟨dy,num,dx,yy,den,canonical,eqn,which⟩ := g
  obtain ⟨s,rs⟩ := readAtRange sat one canonical
  have chosen := select sat which src.x rs
  have choice : Reads w 5362 (firstInput a b s) := by
    simpa [firstInput,parity,one,br.bz] using chosen
  refine ⟨s,rs,op.sq1 _ choice,?_⟩
  intro nz ay nv
  have enabled : w 5106=true := by simp [flags.first,br.az,br.bz,br.vert,nz,ay,nv]
  have n := select sat num (sub sat one dy src.v src.y) cache
  have d := select sat den (sub sat one dx src.u src.x) (add sat one yy src.y src.y)
  have checked := activeEq sat eqn enabled (op.first _ _ rs d) n
  simp only [parity,Bool.xor_false,br.same,decide_eq_true_eq] at checked
  by_cases sx : a.1=b.1 <;> simpa [sx,numerator,denominator,triple] using checked

structure Second (w : Nat → Bool) (a b : Pair) (s t : F) : Prop where
  slope : Reads w 35130 t
  rx : Reads w 31294 (FourAdd.rx a b s)
  same : w 31803=decide (sameR a b s)
  law : secondEquation a b s t

theorem secondSlope {body : ChipBody} {w : Nat → Bool} (sat : body.LocalHolds w) (one : w 0=true)
    {a b : Pair} (src : InputPoints w a b) (flags : Conditions w) (br : Branch w a b)
    {s} (prior : First w a b s) (g : secondGates body) (op : Products w) : ∃ t, Second w a b s t := by
  simp only [secondGates,Bool.and_eq_true,and_assoc] at g
  obtain ⟨u1,u2,choose,yy,dx,xx,tx,num,den,canon,eqn⟩ := g
  have raw := select sat choose src.x (sub sat one u2 (sub sat one u1 prior.square src.x) src.u)
  have x : Reads w 31294 (rx a b s) := by
    by_cases bz : b.2=0 <;> simpa [rx,firstInput,parity,one,br.bz,bz] using raw
  have sr : w 31803=decide (sameR a b s) := by
    simp only [flags.sameR,br.bz,same x src.x]
    by_cases bz : b.2=0 <;> simp [sameR,bz]
  obtain ⟨t,rt⟩ := readAtRange sat one canon
  refine ⟨t,rt,x,sr,?_⟩
  intro ay nv distinct
  have enabled : w 31804=true := by simp [flags.second,br.az,br.vert,sr,ay,nv,distinct]
  have twice := add sat one yy src.y src.y
  have n := select sat num (add sat one tx prior.square (add sat one xx prior.square prior.square)) twice
  have d := select sat den twice (sub sat one dx src.x x)
  have law := activeEq sat eqn enabled (op.second _ _ rt d) n
  by_cases bz : b.2=0 <;> simpa [parity,one,br.bz,bz,firstInput,tangentNum] using law

theorem xy {body : ChipBody} {w : Nat → Bool} (sat : body.LocalHolds w) (one : w 0=true) {a b : Pair}
    (src : InputPoints w a b) (br : Branch w a b) {s t} (prior : First w a b s) (next : Second w a b s t)
    (g : lastGates body) (op : Products w) :
    Reads w 62084 (affineResult a b s t).1 ∧ Reads w 63361 (affineResult a b s t).2 := by
  simp only [lastGates,Bool.and_eq_true,and_assoc] at g
  obtain ⟨part,ss,ux,vx,dx,vy⟩ := g
  have rs := fromZero_sound sat one part prior.slope
  rw [br.bz] at rs
  have slope := sub sat one ss next.slope rs
  simp only [decide_eq_true_eq] at slope
  change Reads w 36407 (nextSlope b s t) at slope
  have x := sub sat one vx (sub sat one ux (op.sq2 _ slope) next.rx) src.x
  exact ⟨x,sub sat one vy (op.last _ _ slope (sub sat one dx src.x x)) src.y⟩

theorem sound {body : ChipBody} {w : Nat → Bool} (sat : body.LocalHolds w) (one : w 0=true)
    {out t} (flags : Trees.check t body) (g1 : firstGates body) (g2 : secondGates body) (g3 : lastGates body)
    (returned : ret body out) (op : Products w) (p q : Point) (hp : p.onCurve) (hq : q.onCurve)
    (src : InputPoints w (coordinates p) (coordinates q)) (cache : Reads w 1021 (triple ((coordinates q).1*(coordinates q).1)))
    (k : Fin 510) : parity w (out[k.val]?.getD #[]).toList=coordBit (coordinates ((p.add q).add p)) k := by
  let a := coordinates p
  let b := coordinates q
  have ctl := t.sound sat one flags
  have br := branches ctl src
  obtain ⟨s,first⟩ := firstSlope sat one src cache ctl br g1 op
  obtain ⟨r,second⟩ := secondSlope sat one src ctl br first g2 op
  obtain ⟨x,y⟩ := xy sat one src br first second g3 op
  have curve := correct p q hp hq first.law second.law
  rw [←curve]
  simp only [ret,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at returned
  obtain ⟨decl,sel⟩ := returned
  obtain ⟨⟨s0,s1⟩,s2⟩ := sel k.val k.isLt
  have z := mux_sound body sat s0
  have v := mux_sound body sat s1
  have f := mux_sound body sat s2
  have bit : parity w (tail.formulaBit k.val)=coordBit (affineResult a b s r) k := by
    by_cases hi : k.val<255
    · simpa [Tail.formulaBit,tail,hi,coordBit,parity,k.isLt] using readBit x hi
    · simpa [Tail.formulaBit,tail,hi,coordBit,parity,k.isLt] using readBit y (show k.val-255<255 by omega)
  simp only [decl,Array.getElem?_ofFn,dite_eq_left k.isLt,Option.getD_some,parity,Bool.xor_false]
  simp only [parity,Bool.xor_false,one,Bool.true_xor,bit] at z v f
  rw [f,v,z,pairBits src.x src.y k,pairBits src.u src.v k,br.az,br.vert,second.same]
  change _=coordBit (result a b s r) k
  by_cases az : a.2=0 <;> by_cases ve : vertical a b <;> by_cases sr : sameR a b s <;>
    simp [a,b] at az ve sr ⊢ <;> simp [result,az,ve,sr,coordBit,ZMod.val_zero]

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourAdd
