import Checks
import RankFree.Availability
import RankFree.Recovery
import RankFree.Load
import RankFree.Adaptive
import RankFree.Observation

/-! RSM4 single-attempt privacy and typed outer protocol. -/
namespace Review.LinkShear
run_cmd auditAxioms [``standard, ``primary_matches, ``secondary_matches, ``valid, ``failure, ``privacy, ``refusal, ``fieldLoss, ``knowledge,
  ``filterRounds, ``allowedPlay, ``stageDraws, ``terminalDraws, ``Transcript.nextDraws,
  ``rawPrivacy, ``Transcript.privacy, ``Transcript.adaptive,
  ``Honest.commitments, ``Honest.uniform, ``Honest.replay, ``Honest.draws, ``Honest.refusal, ``Honest.completeness, ``Honest.recovery,
  ``Recovery.observerBound, ``Recovery.sound, ``Recovery.load, ``Recovery.replay, ``Recovery.complete, ``Recovery.loadSession,
  ``Ironwood.Composition.Adaptive.controlAt]
end Review.LinkShear
