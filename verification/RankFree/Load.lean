import RankFree.Complete
import Review.Load

/-! The same certified circuit and verifier key for both games. -/
noncomputable section
namespace Review.LinkShear.Recovery

def loadSession : IO {i : Instance // (∀ layout, Knowledge (key i.dims) layout) ∧
    Complete i.dims i.width} := do
  let ⟨_,kernel⟩ ← checkedDimensions
  return ⟨⟨_,kernel.dimensions,kernel.certificate.publicSize⟩,sound kernel,complete kernel⟩

end Review.LinkShear.Recovery
