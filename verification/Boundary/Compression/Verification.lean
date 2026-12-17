import Security.Verifier
import Boundary.Compression.Extraction

namespace Ironwood.Boundary
open Security

structure Verification (good : Setup → Prop) (v : Verify) (extractor : Extractor) : Prop where
  limits : ∀ u, good u → VerifierLimits v u
  knowledge : ∀ u, good u → ∀ q, Knowledge v u q extractor

end Ironwood.Boundary
