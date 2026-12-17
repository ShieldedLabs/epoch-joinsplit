import Rust.InnerCodec

/-! Production RSM3 work widths, all 114 inner ciphertexts, 31 nonces,
and the two blinded bridge responses. -/
noncomputable section
namespace Ironwood.Verifier.Rust.EntryCodec
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit epoch_joinsplit.codec epoch_joinsplit.field.gf128 epoch_joinsplit.composition.wire
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500

theorem width (n : U32) (lo : 0 < n.val) (hi : n.val ≤ 9) :
    pow_nonce_bytes n core.num.U64.MAX ⦃ z => z = 2#usize ⦄ := by
  unfold pow_nonce_bytes
  step*

def fieldsAt (xs : List U8) (offset n : ℕ) :=
  List.ofFn fun i : Fin n => Fields.field xs (offset + 16*i.val)

def noncesAt (xs : List U8) (offset n : ℕ) :=
  List.ofFn fun i : Fin n => nonceAt xs (offset + 2*i.val)

structure InnerParsed (xs : List U8) (a : inner.InnerProof) (v : composition.bridge.Responses) : Prop where
  skip : a.cts.skip.val = fieldsAt xs 4 63
  sumcheck : a.cts.sumcheck.val = List.ofFn fun i : Fin 21 =>
    ⟨Fields.field xs (1012 + 32*i.val),Fields.field xs (1012 + 32*i.val + 16)⟩
  ma : a.cts.m_a = Fields.field xs 1684
  mb : a.cts.m_b = Fields.field xs 1700
  frobenius : a.cts.frob.val = fieldsAt xs 1716 7
  initial : a.nonces.init_nonce.val = nonceAt xs 1828
  skipNonce : a.nonces.skip_nonce.val = nonceAt xs 1830
  roundNonce : a.nonces.sumcheck_nonces.val.map UScalar.val = noncesAt xs 1832 21
  mix : a.nonces.rlc_nonce.val = nonceAt xs 1874
  frobNonce : a.nonces.frob_nonces.val.map UScalar.val = noncesAt xs 1876 7
  x : v.x = Fields.field xs 1890
  y : v.y = Fields.field xs 1906

theorem read_inner_eq (π : Slice U8) (r0 : WireReader) (b0 : r0.bytes = π) (p0 : r0.pos.val = 4)
    (fit : 1922 ≤ π.val.length) :
    read_inner r0 21#usize composition.recovery.INNER ⦃ z =>
      ∃ a v, z.1 = .Ok (a,v) ∧ InnerParsed π.val a v ∧
        z.2.bytes = π ∧ z.2.pos.val = 1922 ⦄ := by
  unfold read_inner composition.recovery.INNER inner.InnerPowConfig.TARGET_128
  apply WP.spec_bind (array r0 63#usize (by rw [b0,p0]; simp; omega))
  rintro ⟨_,r1⟩ ⟨skip,rfl,skipEq,b1,p1⟩
  dsimp only at b1 p1
  rw [b0] at b1
  simp [p0] at p1
  apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec _)
  rintro _ rfl
  apply WP.spec_bind (round_fields r1 21#usize (by rw [b1,p1]; simp; omega))
  rintro ⟨_,r2⟩ ⟨sc,rfl,scEq,b2,p2⟩
  dsimp only at b2 p2
  rw [b1] at b2
  simp [p1] at p2
  apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec _)
  rintro _ rfl
  apply WP.spec_bind (scalar r2 (by rw [b2,p2]; omega))
  rintro ⟨_,r3⟩ ⟨rfl,b3,p3⟩
  dsimp only at b3 p3
  rw [b2] at b3
  rw [p2] at p3
  apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec _)
  rintro _ rfl
  apply WP.spec_bind (scalar r3 (by rw [b3,p3]; omega))
  rintro ⟨_,r4⟩ ⟨rfl,b4,p4⟩
  dsimp only at b4 p4
  rw [b3] at b4
  rw [p3] at p4
  apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec _)
  rintro _ rfl
  apply WP.spec_bind (array r4 7#usize (by rw [b4,p4]; simp; omega))
  rintro ⟨_,r5⟩ ⟨fb,rfl,fbEq,b5,p5⟩
  dsimp only at b5 p5
  rw [b4] at b5
  simp [p4] at p5
  apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec _)
  rintro _ rfl
  apply WP.spec_bind (width 5#u32 (by decide) (by decide))
  rintro _ rfl
  apply WP.spec_bind (read_two r5 (by rw [b5,p5]; omega))
  rintro ⟨_,r6⟩ ⟨init,rfl,initEq,b6,p6⟩
  dsimp only at b6 p6
  rw [b5] at b6
  rw [p5] at p6
  apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec _)
  rintro _ rfl
  apply WP.spec_bind (width 8#u32 (by decide) (by decide))
  rintro _ rfl
  apply WP.spec_bind (read_two r6 (by rw [b6,p6]; omega))
  rintro ⟨_,r7⟩ ⟨sk,rfl,skEq,b7,p7⟩
  dsimp only at b7 p7
  rw [b6] at b7
  rw [p6] at p7
  apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec _)
  rintro _ rfl
  apply WP.spec_bind (width 6#u32 (by decide) (by decide))
  rintro _ rfl
  apply WP.spec_bind (round_nonces r7 21#usize (by rw [b7,p7]; simp; omega))
  rintro ⟨_,r8⟩ ⟨ns,rfl,nsEq,b8,p8⟩
  dsimp only at b8 p8
  rw [b7] at b8
  simp [p7] at p8
  apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec _)
  rintro _ rfl
  apply WP.spec_bind (width 4#u32 (by decide) (by decide))
  rintro _ rfl
  apply WP.spec_bind (read_two r8 (by rw [b8,p8]; omega))
  rintro ⟨_,r9⟩ ⟨mix,rfl,mixEq,b9,p9⟩
  dsimp only at b9 p9
  rw [b8] at b9
  rw [p8] at p9
  apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec _)
  rintro _ rfl
  apply WP.spec_bind (width 4#u32 (by decide) (by decide))
  rintro _ rfl
  apply WP.spec_bind (frob r9 (by rw [b9,p9]; omega))
  rintro ⟨_,r10⟩ ⟨nf,rfl,nfEq,b10,p10⟩
  dsimp only at b10 p10
  rw [b9] at b10
  rw [p9] at p10
  apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec _)
  rintro _ rfl
  apply WP.spec_bind (scalar r10 (by rw [b10,p10]; omega))
  rintro ⟨_,r11⟩ ⟨rfl,b11,p11⟩
  dsimp only at b11 p11
  rw [b10] at b11
  rw [p10] at p11
  apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec _)
  rintro _ rfl
  apply WP.spec_bind (scalar r11 (by rw [b11,p11]; omega))
  rintro ⟨_,r12⟩ ⟨rfl,b12,p12⟩
  dsimp only at b12 p12
  rw [b11] at b12
  rw [p11] at p12
  apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec _)
  rintro _ rfl
  apply (WP.spec_ok _).mpr
  refine ⟨_,_,rfl,?_,b12,p12⟩
  constructor <;> dsimp only
  all_goals simp only [Fields.decode,fieldsAt,rounds,nonces,noncesAt,skipEq,scEq,fbEq,
    initEq,skEq,nsEq,mixEq,nfEq,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,
    p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11]
  all_goals rfl

abbrev magic := composition.recovery.MAGIC.val

theorem read_prefix_eq (π : Slice U8) (fit : 1922 ≤ π.val.length) :
    composition.recovery.read_prefix ⟨π,0#usize⟩ 21#usize ⦃ z =>
      if π.val.take 4 = magic then
        ∃ a v, z.1 = .Ok (a,v) ∧ InnerParsed π.val a v ∧
          z.2.bytes = π ∧ z.2.pos.val = 1922
      else z.1 = .Err (toStr "expected RSM3 proof") ⦄ := by
  unfold composition.recovery.read_prefix
  step
  apply WP.spec_bind (take ⟨π,0#usize⟩ 4#usize (by simp))
  rintro ⟨res,next⟩ h
  simp only [show (4#usize).val = 4 from rfl,show (0#usize).val = 0 from rfl,Nat.zero_add,
    List.drop_zero,ite_eq_left (show 4 ≤ π.val.length by omega)] at h
  obtain ⟨x,rfl,eq,buf,pos⟩ := h
  apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec _)
  rintro _ rfl
  have byte (x y : U8) : core.cmp.PartialEqU8.ne x y ⦃ v => v ↔ ¬ x = y ⦄ := by
    apply (WP.spec_ok _).mpr
    simp
  have cmp : core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice
      core.cmp.PartialEqU8) x magic ⦃ v => v ↔ ¬ x = magic ⦄ :=
    by
      unfold core.cmp.impls.PartialEqShared.ne
      simp only [core.cmp.PartialEq.ne.default]
      apply WP.spec_bind (core.slice.cmp.PartialEqSlice.eq_homo_spec _ x magic byte)
      intro b eqv
      simp [eqv]
  apply WP.spec_bind cmp
  intro b h
  rw [Slice.eq_iff,eq,magic_post,Array.val_to_slice] at h
  change b = true ↔ ¬π.val.take 4 = EntryCodec.magic at h
  split
  · rename_i yes
    simp [h.mp yes]
  · rename_i no
    have good := not_not.mp (mt h.mpr no)
    simp only [ite_eq_left good]
    exact read_inner_eq π next buf pos fit

end Ironwood.Verifier.Rust.EntryCodec
