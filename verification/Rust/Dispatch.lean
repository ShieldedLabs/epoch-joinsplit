import Rust.FrameGate

/-! The production dispatcher checks the fixed prefix before any
compression. All malformed prefixes leave the incoming trace untouched. -/
noncomputable section
namespace Ironwood.Verifier.Rust.EntryCodec
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit epoch_joinsplit.codec Ironwood.Boundary
set_option maxHeartbeats 1500000
set_option maxRecDepth 6100

structure Decoded (π : Slice U8) (a : Recovery.Frame) (r : WireReader)
    (f : composition.recovery.Frame) : Prop where
  inner : Matches a f.inner f.responses
  root : bytes f.root.val = Entry.rootBytes a.root
  answers : f.answers.val = Entry.answers a.answers
  mask : f.mask.value = Recovery.value a.mu
  nonce : f.mask.nonce.val = a.nonce.toNat
  source : r.bytes = π
  offset : r.pos.val = 2004
  fits : Fits π.val
  tail : proof (r.bytes.val.drop r.pos.val) = a.tailBytes

def Parses (x : Security.Public) (π : Slice U8)
    (z : core.result.Result (WireReader × composition.recovery.Frame) Str) : Prop :=
  match Recovery.parse (Entry.words x) (proof π.val) with
  | none => ∃ e, z = .Err e
  | some a => ∃ r f, z = .Ok (r,f) ∧ Decoded π a r f

theorem finalFields {xs : List U8} {a : Recovery.Frame} {ws : List UInt64}
    (pass : Recovery.parse ws (proof xs) = some a) :
    Fields.field xs 1986 = Recovery.value a.mu ∧
    nonceAt xs 2002 = a.nonce.toNat ∧ proof (xs.drop 2004) = a.tailBytes := by
  have sz := (parsed pass).fits
  simp only [Recovery.parse,_root_.Bind.bind,Option.bind_eq_some_iff] at pass
  obtain ⟨_,_,_,_,_,_,pass⟩ := pass
  split at pass
  · obtain rfl := Option.some.inj pass
    refine ⟨?_,?_,?_⟩
    · dsimp only
      rw [field_value]
      rfl
    · have two : (xs.drop 2002).take 2 = [xs[2002],xs[2003]] := by
        apply List.ext_getElem
        · simp; omega
        intro j _ hj
        simp only [List.length_cons,List.length_nil] at hj
        interval_cases j <;> simp
      change nonceAt xs 2002 = (UInt32.ofNat (Drift.Data.readLE (proof xs) 2002 2 (by rw [size]; omega))).toNat
      rw [number,two]
      simp [nonceAt,bytes,little,show 2002 < xs.length by omega,
        show 2003 < xs.length by omega]
      scalar_tac
    · apply ByteArray.ext
      apply Array.toList_inj.mp
      simp [proof,ByteArray.data_extract,Recovery.tailStart,Recovery.prefixSize,ByteArray.size,
        List.extract,List.map_drop]
  · contradiction

theorem reject (x : Security.Public) (π : Slice U8) (e : Str)
    (bad : ¬(Fits π.val ∧ π.val.take 4 = magic)) : Parses x π (.Err e) := by
  unfold Parses
  split
  · exact ⟨_,rfl⟩
  · rename_i a pass
    exact (bad ⟨valid_size pass,(parsed pass).tag⟩).elim

theorem offset : composition.recovery.TAIL_START ⦃ i => i = 2004#usize ⦄ := by
  unfold composition.recovery.TAIL_START
  step*

theorem parse_frame (x : Security.Public) (π : Slice U8) :
    composition.recovery.parse_frame π 21#usize ⦃ z => Parses x π z ⦄ := by
  unfold composition.recovery.parse_frame composition.recovery.MAX_PROOF_BYTES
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
    have sz := fits.1
    obtain ⟨a,pass⟩ := success x fits tag
    apply WP.spec_bind (digest r (by rw [src,off]; omega))
    rintro ⟨res,r1⟩ ⟨root,rfl,rootEq,b1,p1⟩
    rw [src,off] at rootEq
    rw [src] at b1
    rw [off] at p1
    apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec _)
    rintro _ rfl
    apply WP.spec_bind (scalar r1 (by rw [b1,p1]; omega))
    rintro ⟨res,r2⟩ ⟨rfl,b2,p2⟩
    rw [b1] at b2
    rw [p1] at p2
    apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec _)
    rintro _ rfl
    apply WP.spec_bind (scalar r2 (by rw [b2,p2]; omega))
    rintro ⟨res,r3⟩ ⟨rfl,b3,p3⟩
    rw [b2] at b3
    rw [p2] at p3
    apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec _)
    rintro _ rfl
    apply WP.spec_bind (scalar r3 (by rw [b3,p3]; omega))
    rintro ⟨res,r4⟩ ⟨rfl,b4,p4⟩
    rw [b3] at b4
    rw [p3] at p4
    apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec _)
    rintro _ rfl
    apply WP.spec_bind (u16 r4 (by rw [b4,p4]; omega))
    rintro ⟨res,r5⟩ ⟨n,rfl,eq,b5,p5⟩
    rw [b4] at b5
    rw [p4] at p5
    apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec _)
    rintro _ rfl
    apply (WP.spec_ok _).mpr
    unfold Parses
    rw [pass]
    obtain ⟨mu,nonce,tail⟩ := finalFields pass
    refine ⟨_,_,rfl,matches_frame (layout pass) matchIV,?_,?_,?_,?_,b5,p5,valid_size pass,?_⟩
    · dsimp only
      rw [rootEq,(parsed pass).root]
    · dsimp only
      rw [b1,p1,b2,p2,(parsed pass).answers,List.ofFn_succ,List.ofFn_succ]
      rfl
    · dsimp only
      rw [b3,p3,← mu]
    · dsimp only
      rw [eq,← nonce]
      have h4 : r4.bytes.val = π.val := congrArg (fun b : Slice U8 => b.val) b4
      simp [nonceAt,h4,p4,show 2002 < π.val.length by omega,show 2003 < π.val.length by omega]
    · rw [b5,p5]; exact tail
  · rename_i tag
    dsimp only at h
    subst res
    apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Err.spec _)
    rintro _ rfl
    apply WP.spec_mono
      (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec _
        (core.convert.FromSame Str) _ (toStr "expected RSM3 proof") rfl)
    rintro _ rfl
    exact reject x π _ (fun h => tag h.2)

end Ironwood.Verifier.Rust.EntryCodec
