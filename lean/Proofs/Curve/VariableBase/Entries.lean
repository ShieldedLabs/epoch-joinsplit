import Proofs.Curve.VariableBase.Bases

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV
open PackedAdder PointFrame PositionalPorts PoseidonProof RecoveryJoinSplit Reduction FieldTrace
open RecoveryJoinSplit.PallasGroup (G forget)
open RecoveryJoinSplit.PointAddition (coordinates)
local instance : NeZero baseModulus := ⟨by decide⟩
local instance : Fact baseModulus.Prime := ⟨Tangent.basePrime⟩
set_option maxRecDepth 8192

def offset (i : Nat) := 9191+2301*i
def addGate (i : Nat) := 4092+1536*i

def tableRun (b : ChipBody) :=
  (List.finRange 8).all fun i =>
    let x := offset i.val
    let e := addGate i.val
    DoubleAddFrame.fieldAdd b e (x+510) (x+510) (x+1278) &&
      DoubleAddFrame.fieldAdd b (e+768) (x+510) (x+1278) (x+2046)

structure Entry (z : Nat → Bool) (pin : Nat) (p : G) : Prop where
  point : (Coords.word pin).Holds z p
  sq : Reads z (pin+510) (XX p)
  triple : Reads z (pin+2046) (FourAdd.triple (XX p))

private theorem nextEntry {b w pin gate I} (tr : Trace b 1276 pin gate w I)
    (one : w 0=true) (order : 1276≤pin) (p : G)
    (dbl : DoubleAddFrame.fieldAdd b gate (pin+510) (pin+510) (pin+1278))
    (add : DoubleAddFrame.fieldAdd b (gate+768) (pin+510) (pin+1278) (pin+2046)) :
    Trace b 1276 (pin+2301) (gate+1536) w (fun z => I z ∧ Entry z pin p) := by
  have first := takePoint tr order p
  have sq := takeField first (by omega) (XX p)
  have twice := takeAdd sq one (by decide) (by omega)
    (by
      unfold DoubleAddFrame.fieldAdd at dbl
      rw [show pin+1278-513=pin+765 by omega,show pin+1278-257=pin+1021 by omega] at dbl
      exact dbl :
      FieldAdd.check b gate (pin+510) (pin+510) (pin+510+255) (pin+510+255+256) (pin+510+255+513) baseModulus)
    (by omega) (by omega) (XX p) (XX p) (fun _ h => ⟨h.2,h.2⟩)
  have times := takeAdd twice one (by decide) (by omega)
    (by
      unfold DoubleAddFrame.fieldAdd at add
      rw [show pin+2046-513=pin+1533 by omega,show pin+2046-257=pin+1789 by omega] at add
      exact add :
      FieldAdd.check b (gate+768) (pin+510) (pin+1278) (pin+510+255+768)
        (pin+510+255+768+256) (pin+510+255+768+513) baseModulus)
    (by omega) (by omega) (XX p) (XX p+XX p) (fun _ h => ⟨h.1.2,h.2⟩)
  exact times.map fun _ _ h => ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.2⟩

def Entries (p q : G) (n : Nat) (z : Nat → Bool) :=
  Header p q z ∧ ∀ i : Fin 8, i.val<n → Entry z (offset i.val) (FourWindows.entry p (-q) i)

theorem entriesTrace {b w p q} (h : Input p q w) (gates : Four.hintGates b) (ok : negations b)
    (run : tableRun b) (n : Nat) (limit : n≤8) :
    Trace b 1276 (offset n) (addGate n) w (Entries p q n) := by
  induction n with
  | zero =>
    exact (headerTrace h gates ok).map (fun _ _ info => ⟨info,fun i hi => by omega⟩)
  | succ n ih =>
    let i : Fin 8 := ⟨n,by omega⟩
    have checks := Bool.and_eq_true_iff.mp (List.all_eq_true.mp run i (List.mem_finRange _))
    have step := nextEntry (ih (by omega)) h.unit (by unfold offset; omega) (FourWindows.entry p (-q) i)
      checks.1 checks.2
    rw [show offset (n+1)=offset n+2301 by unfold offset;omega,
      show addGate (n+1)=addGate n+1536 by unfold addGate;omega]
    apply step.map
    intro z _ d
    refine ⟨d.1.1,fun j hj => ?_⟩
    by_cases lo : j.val<n
    · exact d.1.2 j lo
    · have same : j=i := Fin.ext (by dsimp [i];omega)
      subst j
      exact d.2

theorem Ready.changePins {body w v p old split digit} (r : Ready body w v p old split digit)
    {z : Nat → Bool} (data : Entries p ((natAt w 511:Int) • p) 8 z)
    (keep : ∀ i, 27599 ≤ i → i<110228 → old i=z i) (input : Agree 1276 w z) :
    Ready body w v p z split digit := by
  let n := -((natAt w 511:Int) • p)
  have table (i : Fin 8) (k : Fin 510) := Coords.consecutive.mp (data.2 i i.isLt).point k
  have t (i : Fin 8) (k : Fin 255) : z (9191+2301*i.val+2046+k.val)=packed (FourWindows.entry p n i) (510+k.val) := by
    simpa only [packed,dite_eq_right (show ¬510+k.val<510 by omega),Nat.add_sub_cancel_left] using!
      readBit (data.2 i i.isLt).triple k.isLt
  have args (j : Fin 65) (k : Nat) (hk : k<6124) : old (source j k)=z (source j k) := by
    by_cases low : k<4
    · apply keep <;> simp only [source] <;> split_ifs <;> omega
    let i : Fin 8 := ⟨(k-4)/765,by omega⟩
    let x := (k-4)%765
    by_cases bit : x<510
    · have pin : source j k=9191+2301*i.val+x := by dsimp [i,x,source]; unfold x at bit; split_ifs <;> omega
      rw [pin]
      exact (r.table i ⟨x,bit⟩).trans (table i ⟨x,bit⟩).symm
    · have pin : source j k=9191+2301*i.val+2046+(x-510) := by dsimp [i,x,source]; unfold x at bit; split_ifs <;> omega
      let m : Fin 255 := ⟨x-510,by unfold x;omega⟩
      rw [pin]
      exact (r.triples i m).trans (t i m).symm
  have bits (j : Nat) (hj : j≤64) : FourWindows.bitSum p n old j = FourWindows.bitSum p n z j := by
    unfold FourWindows.bitSum
    rw [keep (27599+j) (by omega) (by omega),keep (27665+j) (by omega) (by omega),
      keep (27731+j) (by omega) (by omega),keep (27797+j) (by omega) (by omega)]
  have sums (j : Nat) (hj : j≤64) : FourWindows.partialSum p n old j=FourWindows.partialSum p n z j := by
    induction j with
    | zero => rw [FourWindows.start,FourWindows.start,bits _ (by decide)]
    | succ j ih => rw [FourWindows.step _ _ _ (by omega : j<64),FourWindows.step _ _ _ (by omega : j<64),
        ih (by omega),bits _ (by omega)]
  refine ⟨input,table,t,r.splitInput,r.scalar,fun k hk => ?_,r.first,r.gates,
    fun j k hk => (r.arguments j k hk).trans (args j k hk),fun j k hk => ?_,fun j k hk => ?_,fun i k hk => ?_,?_⟩
  · exact (keep _ (by omega) (by omega)).symm.trans (r.parts k hk)
  · exact (keep _ (by unfold digitStart;split <;> omega) (by unfold digitStart;split <;> omega)).symm.trans (r.returned j k hk)
  · rw [←keep _ (by unfold digitStart;split <;> omega) (by unfold digitStart;split <;> omega),r.correct j k hk,bits _ (by omega)]
  · rw [←keep _ (by omega) (by omega),r.accumulator i k hk,sums _ (by omega)]
  · rw [←sums _ (by decide),r.equality]
    unfold FourWindows.correction
    rw [keep 27664 (by decide) (by decide),keep 27730 (by decide) (by decide),
      keep 27796 (by decide) (by decide),keep 27862 (by decide) (by decide)]

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV
