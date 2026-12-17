import Rust.Wire
import Boundary.Compression.OuterWindow
import Boundary.Compression.OuterEntry

/-! Successor roots and Merkle siblings share the same 32-byte encoding.
The zero-copy digest view can extend into subsequent messages. Only its
authenticated prefix advances the reader. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Wire
variable {origin : ByteArray}
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit.codec
open Ironwood.Boundary Simulator.Flow EntryCodec
open Draw (bind_eq_ok post)
set_option maxRecDepth 6000
set_option maxHeartbeats 1100000

abbrev Digest := Aeneas.Std.Array U8 32#usize

private theorem root_bytes (xs : List U8) (i : ℕ) (fit : i + 32 ≤ (proof xs).size) :
    Entry.rootBytes (Recovery.fieldAt (proof xs) i (by omega),
      Recovery.fieldAt (proof xs) (i+16) fit) = bytes ((xs.drop i).take 32) := by
  dsimp only [Entry.rootBytes]
  rw [field_bytes,field_bytes,← List.drop_drop,show 32 = 16+16 from rfl,List.take_add]
  exact List.map_append.symm

variable {r : WireReader} {w : WireIn} (h : Aligned origin r w)

include h in
theorem remaining : w.bytes.size - w.offset = r.bytes.val.length - r.pos.val := by
  obtain ⟨_,_,_,xs,same,rest⟩ := h
  simpa [same,size] using congrArg List.length rest

include h in
theorem move {n : ℕ} (fit : w.offset + n ≤ w.bytes.size) {next : WireReader}
    (src : next.bytes = r.bytes) (inc : next.pos.val = r.pos.val + n) :
    Aligned origin next ⟨w.bytes,w.offset + n⟩ := by
  have len := remaining h
  obtain ⟨valid,_,orig,xs,eq,rest⟩ := h
  refine ⟨by rw [src,inc]; omega,fit,orig,xs,eq,?_⟩
  dsimp only
  rw [src,inc,← List.drop_drop,← List.drop_drop,rest]

include h in
theorem digest {a : Digest} {next : WireReader}
    (run : WireReader.read_digest r = ok (.Ok a,next)) :
    ∃ d u, w.digest = some (d,u) ∧ bytes a.val = Entry.rootBytes d ∧ Aligned origin next u := by
  have fits : r.pos.val + 32 ≤ r.bytes.val.length := by
    by_contra bad
    unfold WireReader.read_digest at run
    obtain ⟨⟨res,out⟩,read,run⟩ := bind_eq_ok run
    have short := post read (EntryCodec.take r 32#usize h.1)
    simp only [show (32#usize).val = 32 from rfl,ite_eq_right bad] at short
    cases short
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨_,eq,hv,src,inc⟩ := post run (EntryCodec.digest r fits)
  cases eq
  have len := remaining h
  have fit : w.offset + 32 ≤ w.bytes.size := by omega
  rw [WireIn.digest,dite_eq_left fit]
  refine ⟨_,_,rfl,?_,move h fit src inc⟩
  obtain ⟨_,_,_,xs,same,rest⟩ := h
  rw [hv,← rest]
  cases w
  dsimp only at *
  subst_vars
  exact (root_bytes _ _ fit).symm

include h in
theorem window :
    WireReader.digest_window r ⦃ s =>
      s.val.length = (w.bytes.size-w.offset)/32 ∧
      ∀ n, (s.val.take n).map (fun d => bytes d.val) =
        (w.window n).map Entry.rootBytes ⦄ := by
  have len := remaining h
  obtain ⟨valid,ok,_,xs,same,rest⟩ := h
  unfold WireReader.digest_window
  step as ⟨tail,eq,sz⟩
  simp only [core.slice.Slice.as_chunks,show (32#usize).val = 32 from rfl,
    show ¬ (32:ℕ) = 0 by decide,ite_false,bind_ok]
  apply (WP.spec_ok _).mpr
  simp only [Slice.from_val]
  constructor
  · rw [List.length_ofFn,eq,List.length_drop,len]
  intro n
  apply List.ext_getElem
  · simp [WireIn.window,eq,len]
  intro j hj hk
  simp only [WireIn.window,List.getElem_map,List.getElem_take,List.getElem_ofFn,
    Array.make_val]
  change bytes ((tail.val.drop (j*32)).take 32) = _
  rw [eq,← rest,List.drop_drop,Nat.mul_comm j]
  cases w
  dsimp only at same ⊢
  subst_vars
  exact (root_bytes _ _ _).symm

include h in
theorem advance (count : Usize) (ss : List Security.Digest) (eq : ss.length = count.val)
    (fit : count.val ≤ (w.bytes.size-w.offset)/32) :
    WireReader.advance_digests r count ⦃ z => z.1 = true ∧ Aligned origin z.2 (w.advance ss) ⦄ := by
  have valid := h.1
  have enough := h.2.1
  have bound : w.offset + 32*ss.length ≤ w.bytes.size := by omega
  rw [remaining h] at fit
  unfold WireReader.advance_digests
  step
  step
  split
  · scalar_tac
  step
  step
  refine move h bound rfl ?_
  dsimp only
  rw [eq,Nat.mul_comm 32]
  scalar_tac

end Ironwood.Verifier.Rust.Wire
