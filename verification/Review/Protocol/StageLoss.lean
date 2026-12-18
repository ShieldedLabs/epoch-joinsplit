import Review.Protocol.FoldLoss
import Review.Protocol.Send

/-! Stage boundaries account for the entry points and both link searches.
The final stage has a separate work search for its opening. -/
noncomputable section
namespace Review.Protocol.Honest
open Drift Binary Folding Ironwood Outer Inner Online Boundary Finset
open Sender (Test unitLoss unitPos searchLoss Stage TableAt Next Split Sample)
open OuterProof (Tree FirstResult)
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 1000000

variable {s : Schedule} {b : Shape}

theorem startLoss {D : Type} (O : D → Type) [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
    (width : ℕ) (fit : width ≤ b.m) (test : Test b) (ids : List (Nonce b)) (depth : 0 < b.depth)
    (enough : 2^b.workBits * 128 ≤ ids.length)
    (claim : Binary.Sum F b.m b.depth) (points : Pins F b)
    (y : Fin b.anchors → F) (t : Table F b.m b.depth) (l : List F)
    (pay : Sender.Result b b.depth → ℝ) {d : ℝ} (pos : 0 ≤ d) (cap : ∀ z, pay z ≤ 1)
    (ok : ∀ z, good test z.exit → pay z ≤ d) :
    risk (rounds O width ids b.depth (Folding.start claim points y) t l) pay ≤
      units b width b.depth l.length * unitLoss + test.failure points + d := by
  have aux {n : ℕ} (x : State F b n) (u : Table F b.m n)
      (f : Sender.Result b n → ℝ) (cap : ∀ z, f z ≤ 1)
      (ok : ∀ z, good test z.exit → f z ≤ d) (hn : 0 < n) :
      risk (rounds O width ids n x u l) f ≤
        units b width n l.length * unitLoss + test.failure (fun i => (x.pins i).point) + d := by
    cases n with
    | zero => cases hn
    | succ n => exact roundsLoss O width fit test ids enough x u l f pos cap ok
  exact aux (Folding.start claim points y) t pay cap ok depth

theorem firstLoss (ids : List (Nonce First.shape)) (w : Composition.Word)
    (claim : Stamp → EntryPin → Boundary.Claim) (a : Stamp)
    (enough : 2^First.shape.workBits * 128 ≤ ids.length)
    (pay : FirstResult → ℝ) {d : ℝ} (pos : 0 ≤ d) (cap : ∀ z, pay z ≤ 1)
    (ok : ∀ z, good (Sender.plain First.shape) z.2.exit → pay z ≤ d) :
    risk (initial ids w claim a) pay ≤ 186 * unitLoss + d := by
  rw [initial,risk.bind,risk.ask]
  let c := units First.shape 9 First.shape.depth 0 * unitLoss
  have nn : 0 ≤ c := mul_nonneg (by positivity) unitPos
  refine le_trans (guardedMean (suffixLoss 9 (by decide : 9 ≤ First.shape.m)) _
    (fun _ => c + d) (fun _ => add_nonneg nn pos) (fun _ => risk.le_one _ cap) ?_) ?_
  · intro p valid
    rw [risk.bind,risk.guard _ valid]
    simp only [risk.bind,risk.pure]
    refine le_trans (startLoss Routes.Closed 9 (by decide) (Sender.plain First.shape) ids
      (by decide) enough _ _ _ _ _ _ pos (fun _ => cap _) (fun z hz => ok _ hz)) ?_
    simp [Sender.Test.failure,Sender.plain,c]
  · rw [Fintype.expect_const]
    norm_num [c,units,First.shape,First.schedule,unitLoss]
    linarith

theorem nextLoss [Nonempty (Sample s)] (code : RS.Code s F) (width : ℕ) (fit : width ≤ b.m)
    (layout : Split s b) (u : TableAt s) (tree : Tree s.logN) (r : Stage s)
    (ids : List Link.Trial) (nonces : List (Nonce b)) (many : 2^queryBits * 128 ≤ ids.length)
    (count : r.exit.count = s.shape.fresh 0)
    (test : Test b) (depth : 0 < b.depth) (enough : 2^b.workBits * 128 ≤ nonces.length)
    {loss d : ℝ} (avg : (𝔼 p, test.failure p) ≤ loss) (pos : 0 ≤ d)
    (pay : Next s b → ℝ) (cap : ∀ z, pay z ≤ 1)
    (ok : ∀ z, good test z.result.exit → pay z ≤ d) :
    risk (next code width layout u tree r ids nonces) pay ≤
      ↑(b.anchors * width) * unitLoss + (unitLoss + (unitLoss +
        (units b width b.depth (s.shape.anchors + s.shape.fresh 0) * unitLoss + loss + d))) := by
  rw [next,risk.bind,risk.ask]
  let c := units b width b.depth (outgoing r.exit).length * unitLoss
  have nn : 0 ≤ c := mul_nonneg (by positivity) unitPos
  have len : (outgoing r.exit).length = s.shape.anchors + s.shape.fresh 0 := by
    simp only [outgoing,List.length_append,heads,List.length_ofFn,count]
  refine le_trans (guardedMean (suffixLoss width fit) _
    (fun p => unitLoss + (unitLoss + (c + test.failure p + d)))
    (fun p => add_nonneg unitPos (add_nonneg unitPos (add_nonneg (add_nonneg nn (test.nonneg p)) pos)))
    (fun _ => risk.le_one _ cap) ?_) ?_
  · intro p valid
    have h := add_nonneg (add_nonneg nn (test.nonneg p)) pos
    rw [risk.bind,risk.guard _ valid,risk.bind,Sender.positions]
    refine Sender.queryLoss _ _ _ _ (add_nonneg unitPos h) many le_rfl ?_
    rintro ⟨i,posn,tape⟩
    rw [risk.bind,Sender.weights]
    refine Sender.queryLoss _ _ _ _ h many (by decide) ?_
    rintro ⟨j,w⟩
    simp only [risk.bind,risk.pure]
    exact startLoss _ width fit test nonces depth enough _ _ _ _ _ _ pos
      (fun _ => cap _) (fun z hz => ok _ hz)
  · simp only [expect_add_distrib,Fintype.expect_const,c,len]
    exact add_le_add_right (add_le_add_right (add_le_add_right (add_le_add_left
      (add_le_add_right avg _) _) _) _) _

theorem terminalLoss (u : TableAt Third.schedule) (tree : Tree Third.schedule.logN)
    (r : Stage Third.schedule) (ids : List Link.Trial)
    (many : 2^queryBits * 128 ≤ ids.length) :
    risk (terminal u tree r ids) (fun _ => 0) ≤ unitLoss := by
  rw [terminal,risk.bind]
  conv_rhs => rw [← add_zero unitLoss]
  refine Sender.queryLoss _ _ _ _ le_rfl many le_rfl ?_
  rintro ⟨_,_,_⟩
  exact le_rfl

end Review.Protocol.Honest
