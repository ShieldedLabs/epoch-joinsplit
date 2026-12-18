import Checks
import Review.RSM4.Alignment
import Review.RSM4.Availability
import Review.RSM4.Recovery
import Review.RSM4.Load
import Review.RSM4.Adaptive
import Review.RSM4.Prefix

/-! RSM4 extraction, honest acceptance and statistical zero knowledge. -/
namespace Review.RSM4
run_cmd auditAxioms [``standard, ``primary_matches, ``secondary_matches,
  ``valid, ``failure, ``privacy, ``refusal, ``fieldLoss, ``knowledge,
  ``filterRounds, ``allowedPlay, ``stageDraws, ``terminalDraws, ``Transcript.nextDraws,
  ``Transcript.foldTraces, ``Transcript.opening, ``Transcript.linkValues,
  ``rawPrivacy, ``Transcript.privacy, ``Transcript.adaptive,
  ``Honest.commitments, ``Honest.uniform, ``Honest.replay, ``Honest.draws,
  ``Honest.refusal, ``Honest.completeness, ``Honest.recovery,
  ``Recovery.observerBound, ``Recovery.prefixLaw, ``Recovery.prefixBound,
  ``Recovery.sound, ``Recovery.load, ``Recovery.replay,
  ``Transcript.cacheLaw, ``Transcript.viewLaw, ``Recovery.disclose, ``Recovery.pathsBound,
  ``Recovery.publication, ``Recovery.releasedBound, ``Recovery.normalized,
  ``Recovery.complete, ``Recovery.zeroKnowledge, ``Recovery.loadSession,
  ``Ironwood.Composition.Adaptive.controlAt]
end Review.RSM4
