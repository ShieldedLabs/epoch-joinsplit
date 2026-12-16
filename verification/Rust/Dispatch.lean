import Rust.PublicChannel
import Rust.FrameGate

/-! The production dispatcher checks the fixed prefix before any
compression. All malformed prefixes leave the incoming trace untouched. -/
noncomputable section
namespace Ironwood.Verifier.Rust.EntryCodec
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit epoch_joinsplit.codec epoch_joinsplit.transcript Ironwood.Boundary
open Framing (bytes)
set_option maxHeartbeats 1500000
set_option maxRecDepth 6100

abbrev Start := core.result.Result (outer.exchange.Exchange × inner.InnerProof ×
  composition.bridge.Responses) Str × List Security.Key

def Initializes (f : Channel.Table) (d : Security.Digest) (x : Security.Public)
    (π : Slice U8) (z : Start) : Prop :=
  match Recovery.parse (Entry.words x) (proof π.val) with
  | none => ∃ e, z = (.Err e,[])
  | some a =>
    let s := Channel.absorb f (Channel.empty d) (Entry.publicBytes (Entry.words x))
    ∃ c r i v, z = (.Ok (⟨c,.Read r⟩,i,v),s.calls) ∧ Framing.Stored s c ∧
      Matches a i v ∧ r.bytes = π ∧ r.pos.val = 1922

theorem reject (f : Channel.Table) (d : Security.Digest) (x : Security.Public)
    (π : Slice U8) (e : Str) (bad : ¬(Fits π.val ∧ π.val.take 4 = magic)) :
    Initializes f d x π (.Err e,[]) := by
  unfold Initializes
  split
  · exact ⟨_,rfl⟩
  · rename_i a pass
    exact (bad ⟨valid_size pass,(parsed pass).tag⟩).elim

theorem offset : composition.recovery.TAIL_START ⦃ i => i = 2004#usize ⦄ := by
  unfold composition.recovery.TAIL_START
  step*

theorem begin_eq (f : Channel.Table) (d : Aeneas.Std.Array U8 32#usize)
    (w : Statement.Words) (x : Security.Public) (hw : Statement.limbs w = Entry.words x)
    (π : Slice U8) :
    composition.recovery.begin (Framing.compress f) d 26#usize w.to_slice π 21#usize [] ⦃
      z => Initializes f (Channel.seed (bytes d.val)) x π z ⦄ := by
  unfold composition.recovery.begin composition.recovery.MAX_PROOF_BYTES
  apply WP.spec_bind offset
  rintro _ rfl
  dsimp only
  split
  · apply (WP.spec_ok _).mpr
    apply reject
    unfold Fits
    scalar_tac
  split
  · apply (WP.spec_ok _).mpr
    apply reject
    unfold Fits
    scalar_tac
  step
  step
  split
  · apply (WP.spec_ok _).mpr
    apply reject
    unfold Fits
    scalar_tac
  have fits : Fits π.val := by unfold Fits; scalar_tac
  apply WP.spec_bind (show WireReader.new π ⦃ r => r = ⟨π,0#usize⟩ ⦄ from (WP.spec_ok _).mpr rfl)
  rintro _ rfl
  apply WP.spec_bind (read_prefix_eq π (by have := fits.1; omega))
  rintro ⟨res,r⟩ h
  split at h
  · rename_i tag
    obtain ⟨i,v,rfl,matchIV,src,off⟩ := h
    apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec _)
    rintro _ rfl
    apply WP.spec_bind (Framing.started f d w x hw)
    rintro _ ⟨c,stored,rfl⟩
    obtain ⟨a,pass⟩ := success x fits tag
    apply (WP.spec_ok _).mpr
    unfold Initializes
    rw [pass]
    exact ⟨c,r,i,v,rfl,stored,matches_frame (layout pass) matchIV,src,off⟩
  · rename_i tag
    dsimp only at h
    subst res
    apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Err.spec _)
    rintro _ rfl
    apply WP.spec_bind
      (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec _
        (core.convert.FromSame Str) _ (toStr "expected RSM2 proof") rfl)
    rintro _ rfl
    exact (WP.spec_ok _).mpr (reject _ _ _ _ _ (fun h => tag h.2))

end Ironwood.Verifier.Rust.EntryCodec
