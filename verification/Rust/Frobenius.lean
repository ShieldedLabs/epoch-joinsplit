import Rust.RoundOrder

/-! The extracted Frobenius loop against the raw continuation game.
The invariant interprets the written prefix in Rust order. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Driver
open Aeneas Aeneas.Std Result ControlFlow WP epoch_joinsplit.transcript epoch_joinsplit.field.gf128
open epoch_joinsplit.inner epoch_joinsplit.inner.replay
open Ironwood.Boundary Ironwood.Boundary.Channel
open Ironwood.Boundary.Simulator Ironwood.Boundary.Simulator.Flow
open Ironwood.Security (Game Digest)
open DriftLab (Messages)
set_option maxHeartbeats 320000
set_option maxRecDepth 6000

abbrev Rho := Aeneas.Std.Array F128 7#usize

variable (f : Channel.Table) (proof : InnerProof) (pow : InnerPowConfig) (ns : Tagged.Nonces)
    (next : Series)

def InFrob (target : Speculation.RawLog × Bool) (t : Live) (rho : Rho) (i : Usize) :=
  Valid f t ∧ ∃ (m : ℕ) (msg : Messages F128 m),
    i.val + m = 7 ∧ proof.cts.frob.val.drop i.val = flatten m msg ∧
    play f (Tagged.fb ns m (cv t) msg (fun d ys =>
      next d (rho.val.take i.val ++ gather m ys))) t = target

attribute [local irreducible] Tagged.fb Tagged.game play methods

theorem frob (work : pow.frob_pow_bits = 4#u32)
    (nonces : proof.nonces.frob_nonces.val.map UScalar.val =
      List.ofFn fun j : Fin 7 => (ns (6-j.val)).toNat)
    {t : Live} (valid : Valid f t) (msg : Messages F128 7) (data : proof.cts.frob.val = flatten 7 msg) :
    let target := play f (Tagged.fb ns 7 (cv t) msg fun d ys => next d (gather 7 ys)) t
    verify_frobenius (methods f) proof pow t ⦃ r => Returns f (·.val) next target r ⦄ := by
  intro target
  unfold verify_frobenius
  simp only [F128.ZERO,bind_ok]
  unfold verify_frobenius_loop
  apply loop.spec_decr_nat (fun p => 7 - p.2.2.val)
    (fun p => InFrob f proof ns next target p.1 p.2.1 p.2.2)
  · rintro ⟨ch,rho,i⟩ ⟨ok,m,v,rem,rest,same⟩
    dsimp only at ok rem rest same
    simp only [verify_frobenius_loop.body,FROB_ROUNDS,work]
    cases m with
    | zero =>
      have last : i.val = 7 := by omega
      rw [ite_eq_right (show ¬ i < 7#usize by scalar_tac)]
      apply (WP.spec_ok _).mpr
      refine ⟨ok,?_⟩
      simp only [Tagged.fb,gather,List.append_nil,last,List.take_of_length_le
        (show rho.val.length ≤ 7 by scalar_tac)] at same
      exact same
    | succ m =>
      have lt : i.val < 7 := by omega
      rw [ite_eq_left (show i < 7#usize by scalar_tac)]
      step as ⟨nonce,hn⟩
      step as ⟨x,hx⟩
      have eq : nonce.val = (ns m).toNat := by
        rw [hn,get_nonce (n := 7) nonces lt,show 7-1-i.val = m by omega]
      rw [List.drop_eq_getElem_cons (l := proof.cts.frob.val) (i := i.val) (by scalar_tac),
        flatten] at rest
      obtain ⟨msgEq,tail⟩ := List.cons.inj rest
      rw [Tagged.fb,← msgEq,← hx] at same
      let k : Then := fun d y => Tagged.fb ns m d v.2 fun out ys =>
        next out (rho.val.take i.val ++ gather (m+1) (Function.update ys m y))
      rw [← Std.bind_assoc (f := fun u => (methods f).verify_and_sample u nonce 4#u32)]
      apply WP.spec_bind (frobenius f m k ok x eq)
      rintro ⟨r,out⟩ info
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          InnerError.Insts.CoreConvertFromChannelError.from,Returns]
        exact info.trans same
      | Ok y =>
        obtain ⟨valid',_,cont⟩ := info
        simp only [core.result.Result.Insts.CoreOpsTry.branch]
        step*
        refine ⟨⟨valid',m,v.2,by omega,?_,?_⟩,by omega⟩
        · rw [i1_post]
          exact tail
        · rw [i1_post,a_post,Array.set_val_eq,advance _ _ (by scalar_tac)]
          simp only [k,gather_step,List.append_assoc,List.singleton_append] at cont same ⊢
          exact cont.trans same
  · refine ⟨valid,7,msg,rfl,data,?_⟩
    simp only [show (0#usize).val = 0 by rfl,List.take_zero,List.nil_append]
    rfl

end Ironwood.Verifier.Rust.Driver
