import Checks
import RankFree.Availability
import RankFree.Recovery
import RankFree.Load
import RankFree.Adaptive

/-! RSM4 single-attempt privacy and typed outer protocol. -/
namespace Review.LinkShear
run_cmd auditAxioms [``valid, ``failure, ``privacy, ``refusal, ``fieldLoss, ``knowledge,
  ``filterRounds, ``allowedPlay, ``stageDraws, ``terminalDraws, ``Transcript.nextDraws,
  ``rawPrivacy, ``Transcript.privacy, ``Transcript.adaptive,
  ``Honest.commitments, ``Honest.uniform, ``Honest.replay, ``Honest.draws, ``Honest.refusal, ``Honest.completeness, ``Honest.recovery,
  ``Recovery.sound, ``Recovery.load, ``Recovery.replay, ``Recovery.complete, ``Recovery.loadSession,
  ``Ironwood.Composition.Adaptive.controlAt]
end Review.LinkShear
