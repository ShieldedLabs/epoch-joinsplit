import Rust.Fresh
import Rust.FoldDraw

/-! Recover the actual field list on either side of the probe draw.
This direction starts from arbitrary bytes, including an empty reply. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Wire
variable {origin : ByteArray}
open Aeneas Aeneas.Std Result
open epoch_joinsplit epoch_joinsplit.field.gf128
open Ironwood.Boundary Simulator Simulator.Flow
open EntryCodec (Live)
open Ironwood.Security (Key)
open DriftLab Folding
set_option maxHeartbeats 800000
set_option maxRecDepth 5500

theorem message {r w} (aligned : Aligned origin r w) (f : Channel.Table)
    {prior : List Key} {state : Channel.State} {c : Live} (tracked : Following prior state c)
    {A : Type} {bits : ℕ} (a : Format A bits) (data : A → List F128)
    (bytes : ∀ y, a.bytes y = Entry.fields (data y))
    (order : ∀ u, List.ofFn u = data (a.fromFields u))
    (k : Usize) (len : k.val = a.blocks*4+a.tail)
    {v : Anchors.Values} {next : codec.WireReader} {after : Live}
    (run : outer.exchange.read_and_observe_fields (First.methods f) r c k =
      ok (.Ok v,next,after)) :
    ∃ y u, w.message a = some (y,u) ∧ v.val = data y ∧ Aligned origin next u ∧
      Following prior (Channel.absorb f state (a.bytes y)) after := by
  have h := following_fields aligned f tracked k run
  rw [len] at h
  obtain ⟨x,u,read,fields,moved,seen⟩ := h
  refine ⟨a.fromFields x,u,by rw [WireIn.message,read]; rfl,fields.trans (order x),moved,?_⟩
  rw [bytes,← order]
  exact seen

def headerData {s : Shape} (h : Outer.Wire.Header F128 s) :=
  h.constant :: h.quadratic :: List.ofFn h.slopes

theorem headerOrder (s : Shape) (u : Fin ((Format.header s).blocks*4+(Format.header s).tail) → F128) :
    List.ofFn u = headerData ((Format.header s).fromFields u) := by
  have len : (Format.header s).blocks*4+(Format.header s).tail = s.anchors+2 := by
    simp only [Format.header,Format.plain]; omega
  rw [List.ofFn_congr len,List.ofFn_succ,List.ofFn_succ]
  rfl

theorem pairOrder (s : Shape) (n : ℕ) (pos : 0 < s.workBits)
    (u : Fin ((Format.pairs s n pos).blocks*4+(Format.pairs s n pos).tail) → F128) :
    List.ofFn u = Fold.pairs ((Format.pairs s n pos).fromFields u) := by
  have len : (Format.pairs s n pos).blocks*4+(Format.pairs s n pos).tail = s.fresh n * 2 := by
    simp only [Format.pairs]; omega
  rw [List.ofFn_congr len,List.ofFn_mul,Fold.pairs,List.flatMap_def,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  simp only [List.ofFn_succ,List.ofFn_zero]
  congr 1
  · apply congrArg u
    apply Fin.ext
    change j.val * 2 + 0 = 0 + 2 * j.val
    omega
  · congr 1
    apply congrArg u
    apply Fin.ext
    change j.val * 2 + 1 = 1 + 2 * j.val
    omega

end Ironwood.Verifier.Rust.Wire
