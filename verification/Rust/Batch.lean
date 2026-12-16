module
public import Rust.Leaf.Proof
public import Rust.Authentication

@[expose] public section
noncomputable section
namespace Ironwood.Verifier.Rust
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.outer.opening epoch_joinsplit.field.gf128 epoch_joinsplit.codec
open DriftLab.Binary Ironwood.Commitment.Projection Ironwood.Verifier.Leaf
open scoped Classical
set_option maxHeartbeats 1200000

/-- Lane zero is omitted in each consecutive block on the wire. -/
def chunk (b : Nat) (sent : List F128) (i : Nat) :=
  let stride := 2^b - 1
  (sent.drop (i * stride)).take stride

variable {D C : Type} {q b : ℕ} (path : Path F128 b 0)
  (pos : Fin q → Usize) (y : Fin q → F128) (dig : Fin q → D)
  (leafInst : core.ops.function.Fn C (Usize × Slice F128) D) (leaf : C)
  (rs : Slice F128) (positions : Slice Usize) (values sent scratch : Slice F128)
  (nodes : Authentication.Buffer D)

def LeafCalls : Prop :=
  ∀ (j : Fin q) (v : Slice F128),
    v.val = lanes (restore path (y j) (decode b (chunk b sent.val j.val))) →
    leafInst.call leaf (pos j,v) = ok (dig j)

variable (coins : rs.val = draws path) (ids : positions.val = List.ofFn pos)
  (ys : values.val = List.ofFn y) (wire : sent.val.length = q * (2^b - 1))
  (space : scratch.val.length = 2^b) (fits : 2^b ≤ 32) (buf : nodes.val.length = q)
  (calls : LeafCalls path pos y dig leafInst leaf sent)

include coins ids ys wire space fits buf calls in
private theorem pack (stride : Usize) (stepSize : stride.val = 2^b - 1) :
    batch_loop leafInst rs positions values sent scratch nodes leaf (coefficient path)⁻¹ stride 0#usize
      ⦃ out => out.2.val = List.ofFn fun j => (pos j,dig j) ⦄ := by
  have nv : values.val.length = q := by simp [ys]
  have np : positions.val.length = q := by simp [ids]
  have width : 0 < 2^b := Nat.two_pow_pos b
  have total : q * stride.val = sent.val.length := by rw [stepSize,wire]
  unfold batch_loop
  apply loop.spec_decr_nat (fun p => q - p.2.2.val) (fun p =>
    p.1.val.length = 2^b ∧ p.2.1.val.length = q ∧ p.2.2.val ≤ q ∧
    ∀ j : Fin q, j.val < p.2.2.val → p.2.1.val[j.val]? = some (pos j,dig j))
  · rintro ⟨v,xs,i⟩ ⟨size,nx,le,done⟩
    dsimp only at *
    simp only [batch_loop.body]
    split
    · rename_i lt
      have hi : i.val < q := by scalar_tac
      have upper := Nat.mul_le_mul_right stride.val hi
      rw [Nat.succ_mul,total] at upper
      step
      step
      step
      step
      let j : Fin q := ⟨i.val,hi⟩
      have block : s.val = chunk b sent.val j.val := by
        simp [s_post,List.slice,i2_post,start_post,stepSize,chunk,j]
      have len : s.val.length + 1 = 2^b := by
        rw [← Slice.length,s_post1]; omega
      have shape : v.val.length = 2^rs.val.length := by
        rw [coins,show (draws path).length = b by simpa using length_draws path,size]
      step with reconstruct_leaf_eq rs s v _ _ (by omega) (by omega) shape
      step as ⟨idx,hidx⟩
      have posEq : idx = pos j := by simp [hidx,ids,j]
      have fy : f = y j := by simp [f_post,ys,j]
      have full : scratch1.val = lanes (restore path (y j) (decode b (chunk b sent.val j.val))) := by
        rw [scratch1_post,coins,fy,reconstruct_eq path _ _ len,block]
      rw [posEq,calls j scratch1 full]
      step*
      refine ⟨by rw [full,length_lanes],by simp [s1_post,nx],by omega,?_,by omega⟩
      intro k hk
      rw [s1_post,Slice.set_val_eq]
      by_cases eq : k = j
      · subst k
        exact List.getElem?_set_self (by omega)
      · have ne : k.val ≠ i.val := fun h => eq (Fin.ext h)
        rw [List.getElem?_set_ne (by omega)]
        exact done k (by omega)
    · rename_i ge
      have endPos : q ≤ i.val := by scalar_tac
      simp only [WP.spec_ok]
      apply List.ext_getElem
      · simp [nx]
      intro k hk _
      have h := done ⟨k,by omega⟩ (by omega)
      rw [List.getElem?_eq_getElem hk] at h
      simpa using h
  · simp [space,buf]

include coins ids ys wire space fits buf calls in
/-- One inverse suffices for the entire batch. The output is precisely the
ordered input required by the sparse Merkle verifier. -/
theorem batch_eq (copyD : core.marker.Copy D) :
    batch copyD leafInst rs positions values sent scratch nodes leaf ⦃ out =>
      (out.1 = true ↔ coefficient path ≠ 0) ∧
      (out.1 = true → Authentication.view out.2.2 out.2.2.val.length =
        List.ofFn fun j => ((pos j).val,dig j)) ⦄ := by
  unfold batch
  step with inverse rs
  rw [o_post,coins,weight_eq]
  by_cases z : coefficient path = 0
  · simp [z]
  · rw [ite_eq_right z]
    have width : 0 < 2^b := Nat.two_pow_pos b
    step as ⟨stride,hs⟩
    step with pack path pos y dig leafInst leaf rs positions values sent scratch nodes
      coins ids ys wire space fits buf calls stride (by scalar_tac)
    simp [z,Authentication.view,scratch1_post,List.map_ofFn,Function.comp_def]

theorem advance_eq (reader : WireReader) (count : Usize)
    (valid : reader.pos.val ≤ reader.bytes.val.length)
    (enough : count.val ≤ (reader.bytes.val.length - reader.pos.val) / 32) :
    reader.advance_digests count ⦃ out => out.1 = true ∧ out.2.bytes = reader.bytes ∧
      out.2.pos.val = reader.pos.val + count.val * 32 ∧
      out.2.pos.val ≤ reader.bytes.val.length ⦄ := by
  unfold WireReader.advance_digests
  step
  step
  split
  · scalar_tac
  · step*

end Ironwood.Verifier.Rust
