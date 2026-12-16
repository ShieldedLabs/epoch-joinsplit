import Rust.EntryParser
import Boundary.InnerGame

/-! The decoded Aeneas structure and the mathematical input to each
inner draw. Ciphertexts occur before nonces on the wire. The loop
indices in the verifier count down. -/
noncomputable section
namespace Ironwood.Verifier.Rust.EntryCodec
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit epoch_joinsplit.codec epoch_joinsplit.field.gf128 Ironwood.Boundary
open Ironwood.Boundary.Simulator.Flow
open Framing (bytes)
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200

theorem nonce_value (xs : List U8) (i : ℕ) (fit : i+2 ≤ (proof xs).size) :
    (UInt16.ofNat (Recovery.little (proof xs) i 2 fit)).toNat = nonceAt xs i := by
  have sz := fit
  rw [size] at sz
  have two : (xs.drop i).take 2 = [xs[i],xs[i+1]] := by
    apply List.ext_getElem
    · simp; omega
    intro j _ hj
    simp only [List.length_cons,List.length_nil] at hj
    interval_cases j <;> simp
  rw [number,two]
  simp [nonceAt,bytes,little,show i < xs.length by omega,
    show i+1 < xs.length by omega]
  scalar_tac

structure Layout (xs : List U8) (f : Recovery.Frame) : Prop where
  cipher : ∀ i, Recovery.value (f.ciphertext i) = Fields.field xs (4+16*i.val)
  nonce : ∀ i, (f.nonces i).toNat = nonceAt xs (1828+2*i.val)
  x : Recovery.value f.x = Fields.field xs 1890
  y : Recovery.value f.y = Fields.field xs 1906

theorem layout {xs : List U8} {f : Recovery.Frame} {ws : List UInt64}
    (pass : Recovery.parse ws (proof xs) = some f) : Layout xs f := by
  simp only [Recovery.parse,_root_.Bind.bind,Option.bind_eq_some_iff] at pass
  obtain ⟨_,_,_,_,_,_,pass⟩ := pass
  split at pass
  · obtain rfl := Option.some.inj pass
    refine ⟨fun i => ?_,fun i => nonce_value _ _ _,?_,?_⟩
    all_goals dsimp only; rw [field_value]; rfl
  · contradiction

structure Matches (f : Recovery.Frame) (a : inner.InnerProof) (v : composition.bridge.Responses) : Prop where
  skip : a.cts.skip.val = List.ofFn (Tagged.pads f).skip
  rounds : a.cts.sumcheck.val = List.ofFn fun j : Fin 21 =>
    ⟨Recovery.value (f.ciphertext ⟨63+2*j.val,by omega⟩),
      Recovery.value (f.ciphertext ⟨64+2*j.val,by omega⟩)⟩
  left : a.cts.m_a = (Tagged.pads f).a
  right : a.cts.m_b = (Tagged.pads f).b
  frobenius : a.cts.frob.val = List.ofFn fun j : Fin 7 =>
    Recovery.value (f.ciphertext ⟨107+j.val,by omega⟩)
  initial : a.nonces.init_nonce.val = (f.nonces 0).toNat
  skipNonce : a.nonces.skip_nonce.val = (f.nonces 1).toNat
  roundNonce : a.nonces.sumcheck_nonces.val.map UScalar.val =
    List.ofFn fun j : Fin 21 => (Tagged.roundNonce f (20-j.val)).toNat
  mix : a.nonces.rlc_nonce.val = (f.nonces 23).toNat
  frobNonce : a.nonces.frob_nonces.val.map UScalar.val =
    List.ofFn fun j : Fin 7 => (Tagged.frobNonce f (6-j.val)).toNat
  x : v.x = Recovery.value f.x
  y : v.y = Recovery.value f.y

theorem matches_frame {xs : List U8} {f : Recovery.Frame} {a : inner.InnerProof}
    {v : composition.bridge.Responses} (h : Layout xs f) (p : InnerParsed xs a v) :
    Matches f a v := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,p.x.trans h.x.symm,p.y.trans h.y.symm⟩
  · rw [p.skip,fieldsAt]
    apply congrArg List.ofFn
    funext i
    exact (h.cipher ⟨i.val,by omega⟩).symm
  · rw [p.sumcheck]
    apply congrArg List.ofFn
    funext i
    rw [h.cipher,h.cipher]
    dsimp only
    rw [show 4+16*(63+2*i.val) = 1012+32*i.val by omega,
      show 4+16*(64+2*i.val) = 1012+32*i.val+16 by omega]
  · exact p.ma.trans (h.cipher 105).symm
  · exact p.mb.trans (h.cipher 106).symm
  · rw [p.frobenius,fieldsAt]
    apply congrArg List.ofFn
    funext i
    rw [h.cipher]
    dsimp only
    rw [show 4+16*(107+i.val) = 1716+16*i.val by omega]
  · exact p.initial.trans (h.nonce 0).symm
  · exact p.skipNonce.trans (h.nonce 1).symm
  · rw [p.roundNonce,noncesAt]
    apply congrArg List.ofFn
    funext i
    rw [Tagged.round_at,h.nonce]
    dsimp only
    rw [show 1828+2*(2+i.val) = 1832+2*i.val by omega]
  · exact p.mix.trans (h.nonce 23).symm
  · rw [p.frobNonce,noncesAt]
    apply congrArg List.ofFn
    funext i
    rw [Tagged.frob_at,h.nonce]
    dsimp only
    rw [show 1828+2*(24+i.val) = 1876+2*i.val by omega]

theorem prefix_frame (π : Slice U8) {f : Recovery.Frame} {ws : List UInt64}
    (pass : Recovery.parse ws (proof π.val) = some f) :
    composition.recovery.read_prefix ⟨π,0#usize⟩ 21#usize ⦃ z =>
      ∃ a v, z.1 = .Ok (a,v) ∧ Matches f a v ∧ z.2.bytes = π ∧ z.2.pos.val = 1922 ⦄ := by
  have p := parsed pass
  apply WP.spec_mono (read_prefix_eq π (by have := p.fits; omega))
  intro z h
  rw [ite_eq_left p.tag] at h
  obtain ⟨a,v,eq,read,buf,len⟩ := h
  exact ⟨a,v,eq,matches_frame (layout pass) read,buf,len⟩

end Ironwood.Verifier.Rust.EntryCodec
