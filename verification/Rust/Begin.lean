import Rust.Dispatch
import Rust.PublicChannel

/-! Production initialization, including the caller's oracle. -/
noncomputable section
namespace Ironwood.Verifier.Rust.EntryCodec
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit epoch_joinsplit.codec epoch_joinsplit.transcript Ironwood.Boundary
open epoch_joinsplit.recovery
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

theorem statement {C : R1CS.ChipCircuit} (d : Dimensions C) (b : Statement.Input) :
    public_words b ⦃ w =>
      Statement.PublicPrefix (binary d (Statement.bytes b)) (Statement.limbs w) ∧
      Statement.limbs w = Entry.words (Statement.bytes b) ⦄ := by
  apply WP.spec_mono (WP.spec_and (Statement.publicPrefix d b) (Statement.refines b))
  intro w h
  refine ⟨h.1,?_⟩
  apply List.ext_getElem
  · simp [Statement.limbs,Entry.words]
  intro i _ hi
  simp only [Entry.words,List.length_ofFn] at hi
  simp only [Statement.limbs,List.getElem_map,Entry.words,List.getElem_ofFn]
  rw [h.2 ⟨i,hi⟩ (by simp; omega)]

abbrev Seed := Aeneas.Std.Array U8 32#usize
abbrev Live := OracleChannel (List Security.Key)

def initial (f : Channel.Table) (d : Seed) (x : Security.Public) :=
  Channel.absorb f (Channel.empty (Channel.seed (bytes d.val))) (Entry.publicBytes (Entry.words x))

def Started (f : Channel.Table) (d : Seed) (x : Security.Public) (π : Slice U8)
    (z : core.result.Result (WireReader × Live × composition.recovery.Frame) Str) : Prop :=
  match Recovery.parse (Entry.words x) (proof π.val) with
  | none => ∃ e, z = .Err e
  | some a =>
    let s := initial f d x
    ∃ r c b, z = .Ok (r,⟨c,s.calls⟩,b) ∧ Decoded π a r b ∧ Framing.Stored s c

theorem begin_with_oracle (f : Channel.Table) (d : Seed) (w : Statement.Words)
    (x : Security.Public) (hw : Statement.limbs w = Entry.words x) (π : Slice U8) :
    composition.recovery.begin_with_oracle (Framing.keyOracle f) d 26#usize w.to_slice π
      21#usize [] ⦃ z => Started f d x π z ⦄ := by
  unfold composition.recovery.begin_with_oracle
  apply WP.spec_bind (parse_frame x π)
  intro z h
  unfold Parses at h
  unfold Started
  cases pass : Recovery.parse (Entry.words x) (proof π.val) with
  | none =>
    rw [pass] at h
    obtain ⟨e,rfl⟩ := h
    apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Err.spec _)
    rintro _ rfl
    apply WP.spec_mono
      (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec _
        (core.convert.FromSame Str) _ e rfl)
    rintro _ rfl
    exact ⟨e,rfl⟩
  | some a =>
    rw [pass] at h
    obtain ⟨r,b,rfl,read⟩ := h
    apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec _)
    rintro _ rfl
    apply WP.spec_bind
      (show OracleChannel.from_public (Framing.keyOracle f) d 26#usize w.to_slice [] ⦃ z =>
         ∃ c, Framing.Stored (initial f d x) c ∧ z = some ⟨c,(initial f d x).calls⟩ ⦄ from by
        unfold OracleChannel.from_public
        apply WP.spec_bind (Framing.started f d w x hw)
        rintro _ ⟨c,stored,rfl⟩
        exact (WP.spec_ok _).mpr ⟨_,stored,rfl⟩)
    rintro _ ⟨c,stored,rfl⟩
    exact (WP.spec_ok _).mpr ⟨r,c,b,rfl,read,stored⟩

end Ironwood.Verifier.Rust.EntryCodec
