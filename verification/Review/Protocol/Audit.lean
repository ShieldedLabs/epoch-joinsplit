import Checks
import Review.Protocol.Alignment
import Review.Protocol.Availability
import Review.Protocol.Recovery
import Review.Protocol.Load
import Review.Protocol.Adaptive
import Review.Protocol.Prefix

/-! Extraction, honest acceptance and statistical zero knowledge. -/
namespace Review.Protocol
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
end Review.Protocol
