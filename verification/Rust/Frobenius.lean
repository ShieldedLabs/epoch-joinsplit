import Rust.RoundOrder
import Rust.ScalarDraw

noncomputable section
namespace Ironwood.Verifier.Rust.Driver
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.transcript epoch_joinsplit.field.gf128 epoch_joinsplit.sumcheck
open epoch_joinsplit.inner epoch_joinsplit.inner.replay
open Ironwood.Boundary Simulator Simulator.Flow
open Ironwood.Security (Digest)
open First (methods)
open Draw (bind_eq_ok post)
open EntryCodec (Live)
open InnerDraw (Clean play)
open Anchors (Values)
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

open DriftLab (Messages)
abbrev Rho := Aeneas.Std.Array F128 7#usize

attribute [local irreducible] Tagged.fb Tagged.game play

variable (f : Channel.Table) (proof : InnerProof) (pow : InnerPowConfig) (ns : Tagged.Nonces)
    (work : pow.frob_pow_bits = 4#u32)
    (nonces : proof.nonces.frob_nonces.val.map UScalar.val =
      List.ofFn fun j : Fin 7 => (ns (6-j.val)).toNat)

include work nonces in
private theorem fb_eq (m : ℕ) (msg : Messages F128 m) (i : Usize) (rem : i.val + m = 7)
    (data : proof.cts.frob.val.drop i.val = flatten m msg)
    {cv : Digest} {c after : Live} (clean : Clean cv c)
    {rho out : Rho}
    (run : verify_frobenius_loop (methods f) proof pow c rho i = ok (.Ok out,after)) :
    ∃ d ys, out.val = rho.val.take i.val ++ ordered m ys ∧ Clean d after ∧
      ∀ (next : Tagged.Then) l, Sampling.Consistent f l →
        play f l c (Tagged.fb ns m cv msg next) = play f l after (next d ys) := by
  induction m generalizing i cv c rho with
  | zero =>
    unfold verify_frobenius_loop at run
    rw [unroll] at run
    simp only [verify_frobenius_loop.body,FROB_ROUNDS,
      ite_eq_right (show ¬ i < 7#usize by scalar_tac),bind_ok] at run
    cases Result.ok_injective run
    refine ⟨cv,fun _ => 0,?_,clean,fun _ _ _ => by rw [Tagged.fb]⟩
    simp [ordered,List.take_of_length_le (show out.val.length ≤ i.val by scalar_tac)]
  | succ m ih =>
    have lt : i.val < 7 := by omega
    unfold verify_frobenius_loop at run
    rw [unroll] at run
    obtain ⟨branch,h,run⟩ := bind_eq_ok run
    simp only [verify_frobenius_loop.body,FROB_ROUNDS,
      ite_eq_left (show i < 7#usize by scalar_tac),work] at h
    obtain ⟨nonce,hno,h⟩ := bind_eq_ok h
    obtain ⟨a,ha,h⟩ := bind_eq_ok h
    have no := post hno (Array.index_usize_spec _ _ (by scalar_tac))
    have coord := post ha (Array.index_usize_spec _ _ (by scalar_tac))
    have eq : nonce.val = (ns m).toNat := by
      rw [no,get_nonce (n := 7) nonces lt,show 7-1-i.val = m by omega]
    rw [List.drop_eq_getElem_cons (l := proof.cts.frob.val) (i := i.val) (by scalar_tac),
      flatten,← coord] at data
    obtain ⟨msgEq,tail⟩ := List.cons.inj data
    obtain ⟨mid,obs,h⟩ := bind_eq_ok h
    change VerifierChannel.observe.default (methods f) c a = _ at obs
    unfold VerifierChannel.observe.default at obs
    obtain ⟨s,hs,obs⟩ := bind_eq_ok obs
    have inputs : s.val = [a] := by
      have val := post (P := fun t => t = (Aeneas.Std.Array.make 1#usize [a]).to_slice)
        hs (by step; assumption)
      simp [val,Array.val_to_slice,Array.make_val]
    obtain ⟨⟨r,ch⟩,trial,h⟩ := bind_eq_ok h
    cases r with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        InnerError.Insts.CoreConvertFromChannelError.from] at h
      subst branch
      cases Result.ok_injective run
    | Ok x =>
      obtain ⟨d,ys,hx,kept,replay⟩ := InnerDraw.frob f clean obs eq m (by simp [inputs]) trial
      rw [inputs,msgEq] at replay
      simp [core.result.Result.Insts.CoreOpsTry.branch] at h
      obtain ⟨rho',put,h⟩ := bind_eq_ok h
      obtain ⟨j,add,h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have put' := post put (Array.update_spec rho i x (by scalar_tac))
      have inc : j.val = i.val+1 := post (P := fun t => t.val = i.val+1) add (by step; scalar_tac)
      obtain ⟨e,vs,values,final,rest⟩ := ih msg.2 j (by omega)
        (by rw [inc]; exact tail) kept (rho := rho') run
      refine ⟨e,Function.update vs m x,?_,final,?_⟩
      · rw [values,inc,put',Array.set_val_eq,advance _ _ (by scalar_tac),ordered_step]
        simp
      intro next l ok
      erw [Tagged.fb,replay _ _ ok,rest _ _ ok,hx]

include work nonces in
theorem frob (msg : Messages F128 7) (data : proof.cts.frob.val = flatten 7 msg)
    {cv : Digest} {c after : Live} (clean : Clean cv c) {out : Rho}
    (run : verify_frobenius (methods f) proof pow c = ok (.Ok out,after)) :
    ∃ d ys, out.val = ordered 7 ys ∧ Clean d after ∧
      ∀ (next : Tagged.Then) l, Sampling.Consistent f l →
        play f l c (Tagged.fb ns 7 cv msg next) = play f l after (next d ys) := by
  simp only [verify_frobenius,F128.ZERO,bind_ok] at run
  exact fb_eq f proof pow ns work nonces 7 msg 0#usize rfl data clean run

end Ironwood.Verifier.Rust.Driver
