import Proofs.Curve.VariableBase.Split.Hint

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV
open PackedAdder PointFrame PositionalPorts PoseidonProof RecoveryJoinSplit Reduction FieldTrace
open RecoveryJoinSplit.PallasGroup (G forget)
open RecoveryJoinSplit.PallasGroup.ScalarSplit (image)
local instance : NeZero baseModulus := ⟨by decide⟩
local instance : Fact baseModulus.Prime := ⟨Tangent.basePrime⟩
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem negX (p : G) : X (-p)=X p := by simp [X,coordsNeg]
theorem negY (p : G) : Y (-p)= -Y p := by simp [Y,coordsNeg]
theorem endoX (p : G) : X (image p)=(zeta:F)*X p := by simp [X,imageCoords]
theorem endoY (p : G) : Y (image p)=Y p := by simp [Y,imageCoords]

theorem takeNeg {b start pin gate w I y}
    (tr : Trace b start pin gate w I) (unit : w 0=true) (pos : 0<start) (order : start≤pin)
    (ok : Digit.negation b gate y pin (pin+256)) (earlier : y+255≤pin) (p : G)
    (arg : ∀ z, I z → Reads z y (Y p)) :
    Trace b start (pin+511) (gate+511) w (fun z => I z ∧ Reads z (pin+256) (Y (-p))) := by
  obtain ⟨u,ku,old⟩ := tr
  have one := (ku 0 pos).symm.trans unit
  obtain ⟨v,kv,done⟩ := FieldSub.completeWith ok (by decide) u one earlier
    (fun z keep => by rw [decodeLiteral ((keep 0 (by omega)).symm.trans one),decodeLiteral one])
    0 (Y p).val (by rw [decodeLiteral one]; rfl) (arg _ (old u (fun _ _ => rfl)).2) (by decide) (ZMod.val_lt _)
  refine ⟨v,agree_trans ku (agree_lower kv order),fun z ext => ?_⟩
  obtain ⟨sat,h⟩ := old z (agree_trans kv (agree_lower ext (by omega)))
  obtain ⟨res,more⟩ := done z ext
  refine ⟨fun i hi => ?_,h,?_⟩
  · by_cases lo : i<gate
    · exact sat i lo
    · exact (show gate+(i-gate)=i by omega) ▸ more _ (by omega)
  · rw [negY]
    exact res.trans (by change _ = (baseModulus-(Y p).val)%baseModulus; rfl)

theorem takePoint {b start pin gate w I} (tr : Trace b start pin gate w I) (order : start≤pin) (p : G) :
    Trace b start (pin+510) gate w (fun z => I z ∧ (Coords.word pin).Holds z p) := by
  have first := takeField tr order (X p)
  have second := takeField first (by omega) (Y p)
  exact second.map fun _ _ h => ⟨h.1.1,h.1.2,h.2⟩

noncomputable def plus (p : G) := p+image p
noncomputable def minus (p : G) := p+ -image p

structure Header (p q : G) (w : Nat → Bool) : Prop extends Hint p q w where
  pp : Reads w 3321 (XX p)
  ny : Reads w 3832 (Y (-q))
  fp : Reads w 4087 (X (image p))
  fn : Reads w 4342 (X (image (-q)))
  ap : (Coords.word 4597).Holds w (plus p)
  nfpy : Reads w 5363 (Y (-(image p)))
  am : (Coords.word 5618).Holds w (minus p)
  bp : (Coords.word 6128).Holds w (plus (-q))
  nfny : Reads w 6894 (Y (-(image (-q))))
  bm : (Coords.word 7149).Holds w (minus (-q))
  apSq : Reads w 7659 (XX (plus p))
  amSq : Reads w 7914 (XX (minus p))
  nbpy : Reads w 8425 (Y (-(plus (-q))))
  nbmy : Reads w 8936 (Y (-(minus (-q))))

def negations (b : ChipBody) :=
  Digit.negation b 1537 1021 3576 3832 && Digit.negation b 2048 256 5107 5363 &&
  Digit.negation b 2559 3832 6638 6894 && Digit.negation b 3070 6383 8169 8425 &&
  Digit.negation b 3581 7404 8680 8936

theorem headerTrace {b w p q} (h : Input p q w) (gates : Four.hintGates b) (ok : negations b) :
    Trace b 1276 9191 4092 w (Header p q) := by
  simp only [negations,Bool.and_eq_true,and_assoc] at ok
  obtain ⟨n,nfp,nfn,nbp,nbm⟩ := ok
  have t0 := hintTrace h gates
  have t1 := takeField t0 (by decide) (XX p)
  have t2 := takeNeg t1 h.unit (by decide) (by decide) n (by decide) q (fun _ r => r.1.hint.reads.2)
  have t3 := takeField t2 (by decide) (X (image p))
  have t4 := takeField t3 (by decide) (X (image (-q)))
  have t5 := takePoint t4 (by decide) (plus p)
  have t6 := takeNeg t5 h.unit (by decide) (by decide) nfp (by decide) (image p)
    (fun _ r => by rw [endoY];exact r.1.1.1.1.1.base.reads.2)
  have t7 := takePoint t6 (by decide) (minus p)
  have t8 := takePoint t7 (by decide) (plus (-q))
  have t9 := takeNeg t8 h.unit (by decide) (by decide) nfn (by decide) (image (-q))
    (fun _ r => by rw [endoY];exact r.1.1.1.1.1.1.2)
  have t10 := takePoint t9 (by decide) (minus (-q))
  have t11 := takeField t10 (by decide) (XX (plus p))
  have t12 := takeField t11 (by decide) (XX (minus p))
  have t13 := takeNeg t12 h.unit (by decide) (by decide) nbp (by decide) (plus (-q))
    (fun _ r => r.1.1.1.1.2.2)
  have t14 := takeNeg t13 h.unit (by decide) (by decide) nbm (by decide) (minus (-q))
    (fun _ r => r.1.1.1.2.2)
  apply t14.map
  intro z _ r
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨u,a⟩,d⟩,e⟩,f⟩,g⟩,i⟩,j⟩,k⟩,l⟩,m⟩,o⟩,r⟩,s⟩,v⟩ := r
  exact ⟨u,a,d,e,f,g,i,j,k,l,m,o,r,s,v⟩

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV
