import Review.Protocol.Send
import Review.Challenges.LinkDraw

/-! On a terminal exit the sender samples positions and reveals the
last 96 values. Neither publication nor simulation requires the verifier
to recover the other 32. -/
noncomputable section
namespace Review.Protocol
open Drift Ironwood Boundary Outer Binary Folding Fields
open Privacy.RS Privacy.RS.Concrete Finset
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000

def finishWork (ids : List Link.Trial) (use : Link.Tape → Sampling S₃ → ℝ) :=
  𝔼 aux, SearchTape.draw ids (use aux) (fun _ => 0)

theorem terminalDraws (ids : List Link.Trial) (u : Sender.TableAt S₃)
    (tree : OuterProof.Tree S₃.logN) (r : Sender.Stage S₃)
    (pay : Log Sender.EndOracle → Sender.Last → ℝ) :
    released (Honest.terminal u tree r ids) pay =
    𝔼 pos, finishWork ids fun aux j =>
      pay (finalLog r.exit j aux pos r.column)
        (((Terminal.split r.column).2,j.winner),OuterProof.reveal (OuterProof.encoded S₃ u) tree pos) := by
  rw [Honest.terminal]
  simp only [released_bind,released_pure,List.append_nil]
  erw [SearchTape.success (m := 2^queryBits) (A := Query.Sample S₃ × Link.Tape)]
  rw [← univ_product_univ,expect_product]
  rfl

end Review.Protocol
