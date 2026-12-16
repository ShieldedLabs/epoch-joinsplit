import Proofs.Arithmetic.Residues.NegaSplit
import Proofs.Arithmetic.Binary.ForwardGates

/-! Construct the packed gates leading to the final two words of a signed bit accumulator. A coefficient
certificate connects the requested modular identity to its two terminal
operands. All preceding fresh product or majority bits are calculated first. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
open PackedAdder Reduction ResidueCompress PastaResidues

def affineTerms (c : Int) (x : PinWord) : Nat → Poly
  | 0 => []
  | n+1 => signed (c*2^n) (x n) ++ affineTerms c x n

theorem affineTerms_eval (w : Nat → Bool) (one : w 0=true) (c : Int) (x : PinWord) (k : Nat) :
    eval w (affineTerms c x k)=c*((decode w x k).toNat : Int) := by
  rw [←weighted_decode]
  induction k with
  | zero => simp [affineTerms,weighted,eval]
  | succ n ih =>
    rw [affineTerms,append,signed_eval w one,ih,weighted]
    simp only [boolean,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring

private def before (lo hi : Nat) (e : Equation) := e.gate.all fun gate => lo≤gate && gate<hi

private def certifiedStep (b : ChipBody) (m : Int) (lo hi : Nat) (s : Step) :=
  (before lo hi s.2 && s.2.check m s.1 b) || vanishes m (s.2.terms s.1)

private theorem stepDvd {b : ChipBody} {m : Int} {lo hi : Nat} {w : Nat → Bool} (one : w 0=true)
    (sat : ∀ i, lo≤i → i<hi → HoldsAt b w i) (s : Step) (check : certifiedStep b m lo hi s) :
    m ∣ eval w (s.2.terms s.1) := by
  obtain early|free := Bool.or_eq_true_iff.mp check
  · obtain ⟨used,checked⟩ := Bool.and_eq_true_iff.mp early
    apply s.2.soundUsing checked one
    intro i a d c atGate coeffs
    simp only [before,atGate,Option.all_some,Bool.and_eq_true,decide_eq_true_eq] at used
    exact (gateAt_iff coeffs w).mp (sat i used.1 used.2)
  · exact vanishes_sound free w

private theorem sumsDvd {m : Int} {w : Nat → Bool} (ss : List Step)
    (each : ∀ s∈ss, m ∣ eval w (s.2.terms s.1)) : m ∣ eval w (gateTerms ss) := by
  induction ss with
  | nil => simp [gateTerms,eval]
  | cons s rest ih =>
    rw [gateTerms,List.flatMap_cons,append]
    exact Int.dvd_add (each s (by simp)) (ih fun h hi => each h (by simp [hi]))

structure AccumulatorTerminal where
  trace : Trace
  left : PinWord
  right : PinWord
  target : Nat

/-- Run the production compressor until it reaches its two final words. The
certificate below independently checks those words and every required gate. -/
def compressTerminal : Nat → Acc → Trace → Option AccumulatorTerminal
  | 0,_,_ => none
  | fuel+1,acc,s =>
    if acc.cols.any (fun c => c.size>2) then
      let (next,s) := columnPass acc s
      compressTerminal fuel next s
    else
      let t := ((-acc.const)%acc.modulus).toNat
      if acc.mode == .nega && t+2>2^acc.width then
        compressTerminal fuel {acc with cols := acc.cols.modify 1 (·.push Form.one),const := acc.const-2} s
      else
        let term (lane : Nat) (i : Nat) : List Nat := ((acc.cols[i]?.getD #[])[lane]?.getD Form.zero).toList
        some ⟨s,term 0,term 1,t⟩

def AccumulatorTerminal.terms (s : AccumulatorTerminal) (k : Nat) : Poly :=
  affineTerms 1 s.left k ++ affineTerms 1 s.right k ++ [(.one,-(s.target : Int))]



def AccumulatorTerminal.prefixCheck (s : AccumulatorTerminal) (b : ChipBody) (m k e pin : Nat) (goal : Poly) :=
  decide (0<pin ∧ e≤s.trace.gate ∧ s.trace.pin=pin+(s.trace.gate-e)) &&
  Forward.check b e pin (s.trace.gate-e) &&
  s.trace.equations.all (certifiedStep b m e s.trace.gate) &&
  vanishes m (goal ++ negate (s.terms k ++ gateTerms s.trace.equations.toList))

theorem AccumulatorTerminal.prefixBounds {s : AccumulatorTerminal} {b : ChipBody} {m k e pin goal}
    (ok : s.prefixCheck b m k e pin goal) : 0<pin ∧ e≤s.trace.gate ∧ s.trace.pin=pin+(s.trace.gate-e) := by
  simp only [AccumulatorTerminal.prefixCheck,Bool.and_eq_true,and_assoc,decide_eq_true_eq] at ok
  exact ⟨ok.1,ok.2.1,ok.2.2.1⟩

theorem AccumulatorTerminal.prefixComplete {s : AccumulatorTerminal} {b : ChipBody} {m k e pin goal}
    (ok : s.prefixCheck b m k e pin goal) (w : Nat → Bool) (one : w 0=true)
    (input : ∀ z, Agree pin w z → (m : Int) ∣ eval z goal) :
    ∃ v, Agree pin w v ∧ ∀ z, Agree s.trace.pin v z →
      (∀ i<s.trace.gate-e, HoldsAt b z (e+i)) ∧
      Nat.ModEq m s.target ((decode z s.left k).toNat+(decode z s.right k).toNat) := by
  simp only [AccumulatorTerminal.prefixCheck,Bool.and_eq_true,and_assoc,decide_eq_true_eq] at ok
  obtain ⟨pos,beforeGate,atPin,forward,steps,identity⟩ := ok
  obtain ⟨v,keep,prior⟩ := Forward.complete forward w
  refine ⟨v,keep,fun z ext => ?_⟩
  have old := agree_trans keep (agree_lower ext (by omega))
  have unit := (old 0 pos).symm.trans one
  have lanes := prior z (atPin ▸ ext)
  refine ⟨lanes,?_⟩
  have src := input z old
  have divs := sumsDvd s.trace.equations.toList fun step h =>
    stepDvd unit (fun j h1 h2 => (show e+(j-e)=j by omega) ▸ lanes (j-e) (by omega)) step
      (Array.all_eq_true_iff_forall_mem.mp steps _ (by simpa using h))
  have ident := vanishes_sound identity z
  rw [append,eval_negate,append] at ident
  have targetDvd : (m : Int) ∣ eval z (s.terms k) := by
    convert Int.dvd_sub (Int.dvd_sub src ident) divs using 1; ring
  rw [AccumulatorTerminal.terms,append,append,affineTerms_eval z unit,affineTerms_eval z unit] at targetDvd
  simp only [eval,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Atom.eval,mul_one,add_zero,one_mul] at targetDvd
  rw [Nat.modEq_iff_dvd]
  push_cast
  convert targetDvd using 1; ring

end Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
