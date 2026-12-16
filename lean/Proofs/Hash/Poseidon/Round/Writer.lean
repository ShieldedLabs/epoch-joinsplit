import Proofs.Hash.Poseidon.Round.Construction
import Proofs.Compiler.Witness.Index

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open ResidueIdentity Matrix Reduction CompiledWitness

def inputWordsIn (sparse : Bool) := if sparse then 10 else 6

def roundBounds (d : ChipDef) (sparse : Bool) := d.body.checkPinBounds &&
  decide (255*inputWordsIn sparse≤64*d.body.usedWords) &&
  d.output.all (fun v => v.all (fun k => decide (k≤64*d.body.usedWords)))

structure FusedWriter (C : ChipCircuit) where
  member : GroupMember C
  definition : ChipDef
  params : Fused
  schedule : BatchRegion member.group.body 2304 3835 6391 partialArgs
  correct : params.check member.group.body
  returns : fusedReturns definition
  bounds : roundBounds {definition with body:=member.group.body} false

def RoundSite.adjust (a : RoundSite) (g : ChipGroup) (d : ChipDef) (i : Fin 64) : RoundSite :=
  {a with group:=g,definition:=d,index:=i}

structure RoundWriter (C : ChipCircuit) (s : Schedule) (i : Fin 64) where
  site : RoundSite
  member : site.group∈C.groups.toList
  active : site.instanceIndex<site.group.invocations
  bounds : roundBounds {site.definition with body:=site.group.body} site.sparse
  code : Option Program
  build : ∀ v : V, ∃ w, RoundValues {site.definition with body:=site.group.body}
    (ordinaryArgs (s.round i) v site.sparse) (sboxResult (s.round i).mix (isFull i) v (s.round i).add) w ∧
    match code with
    | none => True
    | some prog => Matches w prog.finish.regs (run prog.ops (ordinaryArgs (s.round i) v site.sparse))

def roundWriter? {C : ChipCircuit} (s : Schedule) (i : Fin 64) (raw : RoundSite) (tuned : Bool)
    (fused : Option (FusedWriter C)) : Option (RoundWriter C s i) := do
  if f : isFull i then
    let g ← groupByName C raw.group.body.name
    let d := {raw.definition with body:=g.group.body}
    if ck : raw.sparse=false ∧ raw.instanceIndex<g.group.invocations ∧ roundBounds d raw.sparse ∧
        (full (s.round i).mix tuned).check d then
      return ⟨raw.adjust g.group raw.definition i,g.member,ck.2.1,ck.2.2.1,some (full (s.round i).mix tuned),fun v => by
        obtain ⟨w,valid,regs⟩ := fullWitness ck.2.2.2 v (s.round i).add
        exact ⟨w,by simpa only [RoundSite.adjust,ck.1,ordinaryArgs,Bool.false_eq_true,ite_false,f] using And.intro valid regs⟩⟩
    else none
  else
    have partialRound := Bool.eq_false_iff.mpr f
    if let some writer := fused then
      let g := writer.member
      let d := {writer.definition with body:=g.group.body}
      if ck : raw.group.wordBase=g.group.wordBase ∧ raw.sparse=false ∧ raw.instanceIndex<g.group.invocations ∧
          writer.params.m=(s.round i).mix then
        return ⟨raw.adjust g.group writer.definition i,g.member,ck.2.2.1,ck.2.1 ▸ writer.bounds,none,fun v => by
          obtain ⟨w,valid⟩ := fusedWitness (d:=d) writer.schedule writer.correct writer.returns v (s.round i).add
          exact ⟨w,by simpa only [RoundSite.adjust,ck.2.1,ordinaryArgs,Bool.false_eq_true,ite_false,partialRound,←ck.2.2.2] using And.intro valid trivial⟩⟩
      else none
    else
      let g ← groupByName C raw.group.body.name
      let d := {raw.definition with body:=g.group.body}
      if ck : raw.sparse=true ∧ raw.instanceIndex<g.group.invocations ∧ roundBounds d raw.sparse ∧
          sparseMix (s.round i).mix=(s.round i).mix ∧ (sparseRound ((s.round i).mix 0 0)).check d then
        return ⟨raw.adjust g.group raw.definition i,g.member,ck.2.1,ck.2.2.1,some (sparseRound ((s.round i).mix 0 0)),fun v => by
          obtain ⟨w,valid,regs⟩ := sparseWitness ck.2.2.2.1 ck.2.2.2.2 v
          exact ⟨w,by simpa only [RoundSite.adjust,ck.1,partialRound] using And.intro valid regs⟩⟩
      else none

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
