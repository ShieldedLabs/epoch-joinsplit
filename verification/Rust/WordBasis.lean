import Rust.ByteMap
import Rust.Simd

/-! Construct the two halves of the quadratic word basis and
advance their images by one Frobenius squaring. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.SwitchBasis
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit.field.gf128 epoch_joinsplit.field.linear
open Ironwood.Inner Ironwood.Verifier.Arithmetic DriftLab
set_option maxHeartbeats 900000
set_option maxRecDepth 5400

abbrev Vec := Profiles.Vec F128
abbrev Image := ByteTable.Basis

private theorem shift_one (i : Usize) (lt : i.val < 64) :
    1#u64 <<< i ⦃ x => evalWord x.val = monbijouX64 ^ i.val ⦄ := by
  have fit : 1 <<< i.val < U64.size := by
    rw [Nat.shiftLeft_eq,one_mul,show U64.size = 2^64 by scalar_tac]
    exact Nat.pow_lt_pow_right (by decide) lt
  step as ⟨u,h⟩
  rw [h,Nat.mod_eq_of_lt fit,eval_shift]
  simp [evalWord]

theorem basis (i : Usize) (lt : i.val < 128) :
    F128.basis i ⦃ x => x = gf128TraceBasis.basis ⟨i.val,lt⟩ ⦄ := by
  have zero : evalWord (0#u64).bv.toNat = 0 := gf64FromU64_zero
  unfold F128.basis
  split
  · rename_i low
    let j : Fin 64 := ⟨i.val,by scalar_tac⟩
    apply spec_bind (shift_one i j.isLt)
    intro u h
    rw [new_eq,spec_ok,pack,zero,show u.bv.toNat = u.val by rfl,h]
    rw [show (⟨i.val,lt⟩ : Fin 128) = j.castAdd 64 by rfl,basis_low,gf64FromU64_shiftLeft_one]
    rfl
  · step as ⟨k,hk⟩
    let j : Fin 64 := ⟨k.val,by scalar_tac⟩
    apply spec_bind (shift_one k j.isLt)
    intro u h
    rw [new_eq,spec_ok,pack,zero,show u.bv.toNat = u.val by rfl,h]
    rw [show (⟨i.val,lt⟩ : Fin 128) = Fin.natAdd 64 j by
      apply Fin.ext; simp only [Fin.val_natAdd,j]; scalar_tac,basis_high,gf64FromU64_shiftLeft_one]
    rfl

abbrev Step := Image → Usize → Result (ControlFlow (Image × Usize) Image)

/-- Each iteration reads the current coordinate and replaces just that one. -/
theorem sweep (body : Step) {a : Image} (v : Vec)
    (next : ∀ (b : Image) (i : Usize) (lt : i.val < 128),
      b.val[i.val]'(by scalar_tac) = a.val[i.val]'(by scalar_tac) →
      body b i ⦃ flow => ∃ (c : Image) (j : Usize), flow = .cont (c,j) ∧
        c.val = b.val.set i.val (v ⟨i.val,lt⟩) ∧ j.val = i.val+1 ⦄)
    (stop : ∀ b (i : Usize), i.val = 128 → body b i = ok (.done b)) :
    loop (fun (b,i) => body b i) (a,0#usize) ⦃ out => out.val = List.ofFn v ⦄ := by
  apply loop.spec_decr_nat (fun s => 128 - s.2.val)
    (fun s => s.2.val ≤ 128 ∧ ∀ (j : Fin 128), s.1.val[j.val]'(by scalar_tac) =
      if j.val < s.2.val then v j else a.val[j.val]'(by scalar_tac))
  · rintro ⟨b,i⟩ ⟨le,data⟩
    dsimp only at le data ⊢
    by_cases lt : i.val < 128
    · have eq := data ⟨i.val,lt⟩
      rw [ite_eq_right (by simp)] at eq
      apply spec_mono (next b i lt eq)
      rintro _ ⟨c,j,rfl,hc,hj⟩
      refine ⟨⟨by dsimp; omega,?_⟩,by dsimp; omega⟩
      intro k
      simp only [hc,hj]
      by_cases hit : i.val = k.val
      · rw [List.getElem_set,ite_eq_left (by omega),ite_eq_left (by omega)]
        exact congrArg v (Fin.ext hit)
      · rw [List.getElem_set_ne hit,data]
        simp only [show (k.val < i.val) = (k.val < i.val+1) by apply propext; omega]
    · rw [stop _ _ (by omega),spec_ok]
      apply List.ext_getElem
      · simp
      intro j hj _
      rw [List.getElem_ofFn]
      exact (data ⟨j,by scalar_tac⟩).trans (ite_eq_left (by dsimp; scalar_tac))
  · exact ⟨by scalar_tac,fun _ => (ite_eq_right (by scalar_tac)).symm⟩

theorem initial : GaloisTables.word_basis ⦃ a => a.val = List.ofFn gf128TraceBasis.basis ⦄ := by
  unfold GaloisTables.word_basis GaloisTables.word_basis_loop
  simp only [F128.ZERO,bind_ok]
  apply sweep GaloisTables.word_basis_loop.body
  · intro b i lt _
    simp only [GaloisTables.word_basis_loop.body,ite_eq_left (show i < 128#usize by scalar_tac)]
    apply spec_bind (basis i lt)
    rintro _ rfl
    step as ⟨c,hc⟩
    step as ⟨j,hj⟩
    exact ⟨c,j,rfl,by rw [hc,Array.set_val_eq],hj⟩
  · intro b i hi
    simp only [GaloisTables.word_basis_loop.body,ite_eq_right (show ¬ i < 128#usize by scalar_tac)]

theorem square {a : Image} {v : Vec} (input : a.val = List.ofFn v) :
    GaloisTables.square_basis a ⦃ b => b.val = List.ofFn fun i => (v i)^2 ⦄ := by
  unfold GaloisTables.square_basis GaloisTables.square_basis_loop
  apply sweep GaloisTables.square_basis_loop.body
  · intro b i lt eq
    simp only [GaloisTables.square_basis_loop.body,ite_eq_left (show i < 128#usize by scalar_tac)]
    step as ⟨x,hx⟩
    simp only [input,List.getElem_ofFn] at eq
    rw [hx,eq,sq_ok,bind_ok]
    step as ⟨c,hc⟩
    step as ⟨j,hj⟩
    exact ⟨c,j,rfl,by rw [hc,Array.set_val_eq],hj⟩
  · intro b i hi
    simp only [GaloisTables.square_basis_loop.body,ite_eq_right (show ¬ i < 128#usize by scalar_tac)]

end Ironwood.Verifier.Rust.Native.SwitchBasis
