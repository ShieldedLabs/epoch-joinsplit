import Proofs.Hash.Poseidon.Change

/-! Arbitrary-assignment soundness of the complete 64-round permutation,
including both explicit changes of basis when the tuned frame uses them. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open Matrix RecoveryBlake2
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

@[irreducible] def optimizedPrefix (s : Schedule) (v : V) (n : Nat) (small : n≤64) : V :=
  (List.finRange n).foldl (fun x i => (s.round (i.castLE small)).eval (i.castLE small) x) v

theorem prefixNext (s : Schedule) (v : V) (i : Fin 64) :
    optimizedPrefix s v (i.val+1) i.isLt =
    (s.round i).eval i (optimizedPrefix s v i.val i.isLt.le) := by
  simp only [optimizedPrefix,List.finRange_succ_last,List.foldl_append,List.foldl_cons,List.foldl_nil,List.foldl_map]
  rfl

theorem prefixResult {s : Schedule} (model : s.check RecoveryJoinSplit.Orchard.parameters) (x y : F) :
    optimizedPrefix s (initial x y) 64 (by decide) 0=RecoveryJoinSplit.poseidon RecoveryJoinSplit.Orchard.parameters x y := by
  simpa only [optimizedPrefix,Fin.castLE_refl] using derivesPoseidon model x y

structure PermutationEvidence (C : ChipCircuit) (s : Schedule) (a : Fin 64 → RoundSite)
    (roundIndex opIndex : PortIndex) : Prop where
  roundId : ∀ i, (a i).index = i
  wire : ∀ i, (a i).check s C roundIndex = true
  member : ∀ i, (a i).group ∈ C.groups.toList
  active : ∀ i, (a i).instanceIndex < (a i).group.invocations
  round : ∀ i, FrameEvidence C s (a i) opIndex
  firstMatrix : (s.round 0).enter = 1
  first : (a 0).reads (a 0).caller (a 0).side initialSources = true
  adjacent : ∀ i : Fin 63, StepEvidence C s (a i.castSucc) (a i.succ) opIndex

private theorem tracePrefix {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) (placed : checkFramePlacement C.numPackets 0 C.groups.toList)
    {s : Schedule}
    {a : Fin 64 → RoundSite} {rx ix : PortIndex} (trace : PermutationEvidence C s a rx ix)
    (x y : F) (hx : natAt ((a 0).caller.pinVal W (a 0).side) 1 = x.val)
    (hy : natAt ((a 0).caller.pinVal W (a 0).side) 256 = y.val) :
    natAt ((a (Fin.last 63)).caller.pinVal W (a (Fin.last 63)).side) (a (Fin.last 63)).resultPin =
      ZMod.val (optimizedPrefix s (initial x y) 64 (by decide) 0) := by
  let v := initial x y
  have each (n : Nat) (hn : n<64) : AtReturn (a ⟨n,hn⟩) W (optimizedPrefix s v (n+1) hn) := by
    induction n with
    | zero =>
      have inp := initialInput sat (trace.wire 0) trace.first x y hx hy
      intro j
      have base : optimizedPrefix s v (0+1) hn = (s.round 0).eval 0 v := by
        simpa only [show (⟨0,hn⟩ : Fin 64) = 0 from rfl,Fin.val_zero,Fin.val_mk,show optimizedPrefix s v 0 (by decide) = v by simp [optimizedPrefix]] using prefixNext s v ⟨0,hn⟩
      rw [base]
      change _ = (((s.round 0).mix *ᵥ sbox (isFull 0) ((s.round 0).enter *ᵥ v+(s.round 0).add)) j).val
      rw [trace.firstMatrix,Matrix.one_mulVec]
      rw [show (⟨0,hn⟩ : Fin 64) = 0 by rfl]
      simpa only [trace.roundId,v] using physicalRound sat placed (trace.wire 0) (trace.member 0)
        (trace.active 0) (trace.round 0) inp j
    | succ n ih =>
      let k : Fin 63 := ⟨n,by omega⟩
      let i : Fin 64 := k.succ
      have prior := ih (by omega)
      have inp := stepInput sat placed (trace.wire i) (trace.adjacent k) prior
      intro j
      have next : optimizedPrefix s v (n+1+1) hn = (s.round i).eval i (optimizedPrefix s v (n+1) hn.le) :=
        prefixNext s v ⟨n+1,hn⟩
      rw [next]
      rw [show (⟨n+1,hn⟩ : Fin 64)=i by rfl]
      simpa only [Round.eval,trace.roundId] using physicalRound sat placed (trace.wire i)
        (trace.member i) (trace.active i) (trace.round i) inp j
  have done := each 63 (by decide) 0
  have last : natAt ((a (Fin.last 63)).caller.pinVal W (a (Fin.last 63)).side) (a (Fin.last 63)).resultPin =
      ZMod.val (optimizedPrefix s v 64 (by decide) 0) := by
    have lastIndex : (⟨63,by decide⟩ : Fin 64) = Fin.last 63 := rfl
    simpa only [lastIndex,Fin.val_zero,Nat.mul_zero,Nat.add_zero] using done
  exact last

theorem permutation_sound {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) (placed : checkFramePlacement C.numPackets 0 C.groups.toList)
    {s : Schedule} (model : s.check RecoveryJoinSplit.Orchard.parameters)
    {a : Fin 64 → RoundSite} {rx ix : PortIndex} (trace : PermutationEvidence C s a rx ix)
    (x y : F) (hx : natAt ((a 0).caller.pinVal W (a 0).side) 1 = x.val)
    (hy : natAt ((a 0).caller.pinVal W (a 0).side) 256 = y.val) :
    natAt ((a (Fin.last 63)).caller.pinVal W (a (Fin.last 63)).side) (a (Fin.last 63)).resultPin =
      (RecoveryJoinSplit.poseidon RecoveryJoinSplit.Orchard.parameters x y).val := by
  have finish : optimizedPrefix s (initial x y) 64 (by decide) 0 =
      RecoveryJoinSplit.poseidon RecoveryJoinSplit.Orchard.parameters x y := by
    exact prefixResult model x y
  have compat (t : F) : ZMod.val t = (show RecoveryJoinSplit.Base from t).val := rfl
  exact (tracePrefix sat placed trace x y hx hy).trans <|
    (congrArg (fun t : F => ZMod.val t) finish).trans (compat _)
end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
