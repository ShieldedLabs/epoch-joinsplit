import Boundary.Compression.BridgeFlow
import Ironwood.Privacy.Algebra.Order

/-! The online program through alpha. Its only external inputs are the
statement-to-circuit map and the continuation after the mask trial. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open DriftLab Security FieldStream Ironwood.Inner
open Ironwood.Composition (Plan Response Circuit)
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 6000

namespace Weights
open Privacy.Mask
export Ironwood.Privacy.Mask.Weights (linear order slot increasing)

def place (w : Fin 2696 → GF128) : Composition.Word := scatter (w ∘ slot)

end Weights

abbrev Residual (n : ℕ) := Digest × (Fin n → Verifier.Query.Limb)

def response (plan : Draft) : Family 0 (Residual 2) where
  input b := .respond (plan (label b))
  split _ := Bridge.responseSplit
  limit := by decide
  locality _ := Bridge.single _

def answered (z : Plan) (u : GF128) (b : Block) : Response := ⟨z,u,(pair b).1,(pair b).2⟩

def mixing (z : Plan) (u : GF128) : Family 0 (Residual 0) where
  input b := .mix (answered z u b)
  split _ := Bridge.mixingSplit
  limit := by decide
  locality _ := Bridge.single _

def weights : Family 674 (Residual 4) where
  input b := .weights (label b)
  split _ := Bridge.weightsSplit
  limit := by decide
  locality _ := Bridge.weights_local

def nonce (b : Block) := UInt32.ofBitVec ((label b).2.toBitVec.setWidth 32)

def batch (v : Response) (ad : GF128 × GF128) (w : Fin 2696 → GF128) (b : Block) :
    Composition.Batch := ⟨v,ad.1,ad.2,Weights.place w,scalar b⟩

def masking (v : Response) (ad : GF128 × GF128) (w : Fin 2696 → GF128) : Family 0 (Digest × Fin (2^56) × (Fin 1 → Verifier.Query.Limb)) where
  input b := .mask (batch v ad w b) (nonce b)
  split _ := Bridge.alphaSplit
  limit := by decide
  locality _ := Bridge.single _

abbrev Continue := Composition.Batch → GF128 → Flow

def bridge (s : Online.Stamp) (p : Online.EntryPin) (cont : Continue) (draft : Draft) : Flow :=
  (response draft).ask s p fun b u =>
    if (u : GF128) = (0 : GF128) then .stop else
    let z := draft (label b)
    (mixing z u).ask s p fun j ad =>
    let v := answered z u j
    weights.ask s p fun _ w =>
    (masking v ad w).ask s p fun a result =>
    if result.1 = (0 : Fin 256) ∧ result.2 ≠ (0 : GF128) then cont (batch v ad w a) result.2 else .stop

abbrev Outer := Public → Online.Stamp → Online.EntryPin → Continue

def driver (circuit : Public → Circuit) (cont : Outer) : Start :=
  fun x s p => rounds s p (circuit x) (bridge s p (cont x s p))

end Ironwood.Boundary.Simulator.Flow
