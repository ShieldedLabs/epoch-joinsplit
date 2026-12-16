import Proofs.Hash.Poseidon.FrameWitness
import Proofs.Hash.Poseidon.BatchFrameWitness
import Proofs.Hash.Poseidon.ExportTrace

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open PackedAdder Reduction Matrix ResidueIdentity
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

/-- All intermediate field registers in an ordinary round, as well as
the three observable return words. These registers include each child
argument and result needed to construct its called field operations. -/
theorem programWitness {d : ChipDef} {p : Program} (ok : p.check d) (xs : Array F) (arity : p.inputs=xs.size) :
    ∃ w, w 0=true ∧ d.body.LocalHolds w ∧ Agree (Cursor.begin p.inputs).pin (inputWords xs) w ∧
      Matches w p.finish.regs (run p.ops xs) ∧ ∀ j : Fin 3, (outputWord d w j).toNat=(p.eval xs j).val := by
  obtain ⟨w,keep,localGates,regs⟩ := programTrace_complete ok (inputWords_unit xs)
    (arity ▸ inputWords_match xs)
  have h := ok
  simp only [Program.check,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨w,(keep 0 (by simp [Cursor.begin])).symm.trans (inputWords_unit xs),localGates,keep,regs,fun j => ?_⟩
  have eqn := outputWord_returned (ptr:=fun i => p.resultPin (Fin.ofNat 3 i)) h.2 w j
  exact eqn.trans (by simpa only [Fin.ofNat_val_eq_self,Program.resultPin,Program.eval] using regs.get (h.1.1.2.2.2.2 j))

def ordinaryArgs (round : Round) (v : V) (sparse : Bool) :=
  if sparse then arguments v round.add ++ #[round.mix 0 1,round.mix 0 2,round.mix 1 0,round.mix 2 0]
  else arguments v round.add

def sboxResult (m : M) (full : Bool) (v c : V) : V := m *ᵥ sbox full (v+c)

structure RoundValues (d : ChipDef) (args : Array F) (result : V) (pins : Nat → Bool) : Prop where
  unit : pins 0=true
  gates : d.body.LocalHolds pins
  inputs : ∀ i<args.size, natAt pins (1+255*i)=args[i]!.val
  outputs : ∀ j : Fin 3, (outputWord d pins j).toNat=(result j).val

private theorem inputRead {xs : Array F} {n} (arity : n=xs.size) {w}
    (keep : Agree (Cursor.begin n).pin (inputWords xs) w) (i : Nat) (hi : i<xs.size) :
    natAt w (1+255*i)=xs[i]!.val := by
  have cap : (1+255*i)+255≤(Cursor.begin n).pin := by dsimp [Cursor.begin];omega
  exact (preserveWord keep cap).trans (inputWords_read xs i hi)

theorem fullWitness {d : ChipDef} {m : M} {tuned : Bool} (cert : (full m tuned).check d) (v c : V) :
    ∃ w, RoundValues d (arguments v c) (sboxResult m true v c) w ∧
      Matches w (full m tuned).finish.regs (run (full m tuned).ops (arguments v c)) := by
  have arity : (full m tuned).inputs=(arguments v c).size := by cases tuned <;> rfl
  obtain ⟨w,one,gates,keep,regs,ret⟩ := programWitness cert _ arity
  refine ⟨w,⟨one,gates,inputRead arity keep,fun j => ?_⟩,regs⟩
  exact (ret j).trans (congrArg (fun vals : V => (vals j).val) (full_eval m tuned v c))

theorem sparseWitness {d : ChipDef} {r : Round} (matrix : sparseMix r.mix=r.mix) (cert : (sparseRound (r.mix 0 0)).check d)
    (v : V) : ∃ w, RoundValues d (ordinaryArgs r v true) (sboxResult r.mix false v r.add) w ∧
      Matches w (sparseRound (r.mix 0 0)).finish.regs (run (sparseRound (r.mix 0 0)).ops (ordinaryArgs r v true)) := by
  obtain ⟨w,one,gates,keep,regs,ret⟩ := programWitness cert (ordinaryArgs r v true) rfl
  refine ⟨w,⟨one,gates,inputRead rfl keep,fun j => ?_⟩,regs⟩
  apply (ret j).trans
  exact congrArg (fun vs : V => (vs j).val) ((sparse_eval ..).trans (congrArg (fun m : M => sboxResult m false v r.add) matrix))

/-- The tuned partial frame embeds its field computation in the large residue
batch. Canonical input words supply the complete prefix needed by its writer. -/
theorem fusedWitness {d : ChipDef} {f : Fused} (schedule : BatchRegion d.body 2304 3835 6391 partialArgs)
    (cert : f.check d.body) (output : fusedReturns d) (v c : V) :
    ∃ w, RoundValues d (arguments v c) (sboxResult f.m false v c) w := by
  let xs := arguments v c
  let w := inputWords xs
  have state (i : Fin 3) : natAt w (1+255*i.val)=(v i).val := by
    fin_cases i
    · exact inputWords_read xs 0 (by change 0<6;decide)
    · exact inputWords_read xs 1 (by change 1<6;decide)
    · exact inputWords_read xs 2 (by change 2<6;decide)
  have adds (i : Fin 3) : natAt w (766+255*i.val)=(c i).val := by
    fin_cases i
    · exact inputWords_read xs 3 (by change 3<6;decide)
    · exact inputWords_read xs 4 (by change 4<6;decide)
    · exact inputWords_read xs 5 (by change 5<6;decide)
  obtain ⟨z,keep,endOK⟩ := fusedFrame_complete schedule cert output w (inputWords_unit xs) v c state adds
  have h := endOK z (fun _ _ => rfl)
  refine ⟨z,⟨(keep 0 (by decide)).symm.trans (inputWords_unit xs),h.1,?_,h.2⟩⟩
  exact inputRead (n:=6) rfl keep

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
