import Proofs.Hash.Poseidon.Arithmetic.Copies

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open RecoveryBlake2 TransferPrf CompiledWitness PermutationParent

structure ArithmeticBatch {C s} {r : RoundBatch C s} (b : PermutationBatch r) (ix : PortIndex) where
  count : Nat
  job : Fin count → ArithmeticJob b
  valid : ∀ i, (job i).check ix
  unique : Function.Injective (fun i => ((job i).writer.member.group.wordBase,(job i).inv))
  roundApart : ∀ i j, (job i).writer.member.group.wordBase≠(r.frame j).site.group.wordBase
  parentApart : ∀ i, (job i).writer.member.group.wordBase≠b.member.group.wordBase

def ArithmeticBatch.load? {C s} {r : RoundBatch C s} (b : PermutationBatch r) (f : ArithmeticFamilies C)
    (uses : Array ChildUse) (ix : PortIndex) : Option (ArithmeticBatch b ix) := do
  let all := streams b
  let jobs ← uses.mapM (makeJob all f)
  let job := fun i : Fin jobs.size => jobs[i.val]
  let n := jobs.size
  if ok : (List.finRange n).all (fun i => (job i).check ix && decide ((job i).writer.member.group.wordBase≠b.member.group.wordBase) &&
      roundOrder.all (fun j => (job i).writer.member.group.wordBase != (r.frame j).site.group.wordBase)) then
    let unique ← uniqueAddresses? (List.finRange n) List.mem_finRange (fun i => ((job i).writer.member.group.wordBase,(job i).inv))
    have tested i := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i (List.mem_finRange _))
    return ⟨n,job,fun i => (Bool.and_eq_true_iff.mp (tested i).1).1,unique.down,
      fun i j => bne_iff_ne.mp (List.all_eq_true.mp (tested i).2 j (roundCoverage _)),
      fun i => of_decide_eq_true (Bool.and_eq_true_iff.mp (tested i).1).2⟩
  else none

theorem RoundBatch.Installed.move {C s} {r : RoundBatch C s} {xy W U} (old : r.Installed xy W)
    (keep : ∀ j, let a := (r.frame j).site; Same a.group.body (a.group.pinVal U a.instanceIndex) (a.group.pinVal W a.instanceIndex)) :
    r.Installed xy U := by
  constructor
  · intro j
    dsimp only
    intro e
    have ok := (r.frame j).bounds
    simp only [roundBounds,Bool.and_eq_true] at ok
    have eqn := localEq ok.1.1 (keep j)
    exact (congrArg₂ Bool.and (eqn .a e) (eqn .b e)).trans ((old.gateValues j e).trans (eqn .c e).symm)
  · intro j
    obtain ⟨z,sat,pins⟩ := old.registers j
    exact ⟨z,sat,fun p hp => (keep j _ hp).trans (pins p hp)⟩

theorem PermutationBatch.Installed.move {C s} {r : RoundBatch C s} {b : PermutationBatch r} {xy W U} (old : b.Installed xy W)
    (keep : Preserved W U b.member.group) : b.Installed xy U := by
  have same (i : Fin 2) := keep i.val (i.isLt.trans_le b.active)
  constructor
  · intro i e
    have eqn := localEq b.bounded (same i)
    exact (congrArg₂ Bool.and (eqn .a e) (eqn .b e)).trans ((old.gates i e).trans (eqn .c e).symm)
  · intro i
    obtain ⟨z,sat,pins⟩ := old.registers i
    exact ⟨z,sat,fun p hp => (same i _ hp).trans (pins p hp)⟩

structure ArithmeticBatch.Installed {C s} {r : RoundBatch C s} {b : PermutationBatch r} {ix}
    (p : ArithmeticBatch b ix) (xy : Inputs) (W : Witness C.numWords) : Prop where
  gates : ∀ i, let a := p.job i; a.writer.member.group.body.LocalHolds (a.writer.member.group.pinVal W a.inv)
  copies : ∀ i, (p.job i).Copies ix W
  registers : ∀ i, let a := p.job i
    ∃ w, ArithmeticWords a.selected.op.kind a.writer.member.group.body a.writer.chip (a.fields xy) w ∧
      Same a.writer.member.group.body (a.writer.member.group.pinVal W a.inv) w

def ArithmeticBatch.Keep {C s} {r : RoundBatch C s} {b : PermutationBatch r} {ix} (p : ArithmeticBatch b ix)
    (old now : Witness C.numWords) :=
  ∀ g∈C.groups.toList, ∀ inv<g.invocations,
    (∀ i, ((p.job i).writer.member.group.wordBase,(p.job i).inv)≠(g.wordBase,inv)) →
      Same g.body (g.pinVal now inv) (g.pinVal old inv)

/-- Place every external arithmetic child from both permutations on the same
packed assignment as its calling program. This preserves all 130 parent and
round frames, and the direct squarers expose their integer-square children. -/
theorem ArithmeticBatch.install {C s} {r : RoundBatch C s} {b : PermutationBatch r} {ix} (p : ArithmeticBatch b ix)
    {pub : Witness C.publicWords} {old : Witness C.numWords} {xy}
    (publicOld : C.toInstance.PublicHolds pub old) (words : checkWords C.numWords C.publicWords C.groups.toList)
    (rounds : r.Installed xy old) (parents : b.Installed xy old) :
    ∃ W, C.toInstance.PublicHolds pub W ∧ r.Installed xy W ∧ b.Installed xy W ∧ p.Installed xy W ∧ p.Keep old W := by
  have made i := (p.job i).writer.make ((p.job i).fields xy)
  let values := fun i => (made i).choose
  obtain ⟨W,pu,pins,keep⟩ := installBatch old publicOld words (List.finRange p.count) List.mem_finRange
    (fun i => (p.job i).writer.member.group) (fun i => (p.job i).inv) values (fun i => (p.job i).writer.member.member)
    (fun i => (p.job i).active) p.unique (fun i => (made i).choose_spec.unit)
  have rs := rounds.move (fun j => keep _ (r.frame j).member _ (r.frame j).active
    (fun i eqn => p.roundApart i j (congrArg Prod.fst eqn)))
  have ps := parents.move (fun j active => keep _ b.member.member j active (fun i eqn => p.parentApart i (congrArg Prod.fst eqn)))
  refine ⟨W,pu,rs,ps,⟨fun i e => ?_,fun i => (p.job i).copies (p.valid i) pu.2.2.1 rs ps (made i).choose_spec (pins i),
    fun i => ⟨values i,(made i).choose_spec,pins i⟩⟩,keep⟩
  have ok := p.valid i
  simp only [ArithmeticJob.check,Bool.and_eq_true] at ok
  have eqn := localEq ok.1.1.1.1.1 (pins i)
  exact (congrArg₂ Bool.and (eqn .a e) (eqn .b e)).trans (((made i).choose_spec.gates e).trans (eqn .c e).symm)

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
