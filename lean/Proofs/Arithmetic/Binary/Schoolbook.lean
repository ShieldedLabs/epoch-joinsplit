import Proofs.Arithmetic.Binary.Words

/-! The direct multiplier's schoolbook base cases check an entire selector-bit
partial product, then add its shifted value into the progressing accumulator.
Squaring reuses symmetric pairs and copies the diagonal. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.BinaryWords
open PackedAdder

def low (w : Nat → Bool) (x : Bus) (n : Nat) :=
  ResidueCompress.weighted n fun i => (parity w (bit x i)).toNat

theorem low_succ (w : Nat → Bool) (x : Bus) (j : Nat) :
    low w x (j+1)=low w x j+2^j*(parity w (bit x j)).toNat := rfl

theorem low_lt (w : Nat → Bool) (x : Bus) (j : Nat) : low w x j < 2^j :=
  (ResidueCompress.weighted_bits j _).1

theorem low_full (w : Nat → Bool) (x : Bus) : low w x x.size = value w x :=
  ResidueCompress.weighted_decode ..

theorem singleton_value (w : Nat → Bool) (l : List Nat) :
    value w #[l.toArray] = (parity w l).toNat := by
  rw [← low_full]
  change low w #[l.toArray] (0+1)=_
  rw [low_succ]
  simp [low,ResidueCompress.weighted,bit]

@[simp] theorem empty_value (w : Nat → Bool) : value w #[]=0 := by
  have h := value_lt w #[]
  change value w #[]<1 at h
  omega

private theorem accepted {n : ResidueMajority.Node} {body : ChipBody} {e : Nat}
    (h : n.check body e) {w} (sat : body.LocalHolds w) : n.accept w := by
  rcases n with ⟨out,_|⟨a,b,c⟩⟩
  · trivial
  · exact gateAt_sound h sat

/-- The low n bits of x multiplied by a single selector. -/
def partialWord (body : ChipBody) (s : Cursor) (x : Bus) (b : List Nat) : Nat → Option Result
  | 0 => some ⟨s,#[]⟩
  | j+1 => do
    let a ← partialWord body s x b j
    let node := ResidueMajority.product a.after.pin (bit x j) b
    guard (node.check body a.after.gate)
    return ⟨⟨a.after.gate+node.cost,a.after.pin+node.cost⟩,a.bus++#[node.out.toArray]⟩

theorem partialWord_sound {body : ChipBody} {s : Cursor} {x : Bus} {b : List Nat} {j : Nat} {r : Result}
    (ok : partialWord body s x b j=some r) {w : Nat → Bool} (sat : body.LocalHolds w) (one : w 0=true) :
    value w r.bus = low w x j*(parity w b).toNat ∧ r.bus.size=j := by
  induction j generalizing r with
  | zero =>
    simp [partialWord] at ok
    subst r
    simp [low,ResidueCompress.weighted]
  | succ j ih =>
    cases h : partialWord body s x b j with
    | none => simp [partialWord,h] at ok
    | some a =>
      let n := ResidueMajority.product a.after.pin (bit x j) b
      by_cases checked : n.check body a.after.gate
      · change (do
            let u ← partialWord body s x b j
            let v := ResidueMajority.product u.after.pin (bit x j) b
            guard (v.check body u.after.gate)
            pure (Result.mk ⟨u.after.gate+v.cost,u.after.pin+v.cost⟩ (u.bus++#[v.out.toArray])))=some r at ok
        simp [h,show ResidueMajority.product a.after.pin (bit x j) b=n from rfl,checked] at ok
        subst r
        have eqn := (ResidueMajority.product_iff a.after.pin (bit x j) b w one).mp (accepted checked sat)
        obtain ⟨old,sz⟩ := ih h
        change value w (a.bus++#[n.out.toArray]) = _ ∧ _
        change parity w n.out = _ at eqn
        rw [append_value,old,sz,singleton_value,eqn,low_succ]
        constructor
        · cases parity w b <;> simp
        · simp [sz]
      · simp [partialWord,h,show ResidueMajority.product a.after.pin (bit x j) b=n from rfl,checked] at ok


def rectangular (body : ChipBody) (s : Cursor) (x y : Bus) : Nat → Option Result
  | 0 => some ⟨s,#[]⟩
  | j+1 => do
    let a ← rectangular body s x y j
    let p ← partialWord body a.after x (bit y j) x.size
    addShift body p.after p.bus j a.bus (x.size+j+1)

theorem rectangular_sound {body : ChipBody} {s : Cursor} {x y : Bus} {j : Nat} {r : Result}
    (ok : rectangular body s x y j=some r) {w : Nat → Bool} (sat : body.LocalHolds w) (one : w 0=true) :
    value w r.bus = value w x * low w y j := by
  induction j generalizing r with
  | zero =>
    simp [rectangular] at ok
    subst r
    simp [low,ResidueCompress.weighted]
  | succ j ih =>
    simp only [rectangular,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨a,original,p,partialOk,shifted⟩ := ok
    have hv := (addShift_sound shifted sat one).1
    rw [(partialWord_sound partialOk sat one).1,low_full,ih original] at hv
    have step : 2^j*(value w x*(parity w (bit y j)).toNat)+value w x*low w y j =
        value w x*low w y (j+1) := by rw [low_succ];ring
    rw [step,Nat.mod_eq_of_lt] at hv
    · exact hv
    · rw [show x.size+j+1=x.size+(j+1) by omega,Nat.pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt (value_lt ..) (low_lt ..)

def triangular (body : ChipBody) (s : Cursor) (x : Bus) : Nat → Option Result
  | 0 => some ⟨s,#[]⟩
  | j+1 => do
    let a ← triangular body s x j
    let p ← partialWord body a.after x (bit x j) j
    let t ← addShift body p.after p.bus (j+1) a.bus (2*j+2)
    addShift body t.after #[(bit x j).toArray] (2*j) t.bus (2*j+2)

theorem triangular_sound {body : ChipBody} {s : Cursor} {x : Bus} {j : Nat} {r : Result}
    (ok : triangular body s x j=some r) {w : Nat → Bool} (sat : body.LocalHolds w) (one : w 0=true) :
    value w r.bus = low w x j ^ 2 := by
  induction j generalizing r with
  | zero =>
    simp [triangular] at ok
    subst r
    simp [low,ResidueCompress.weighted]
  | succ j ih =>
    simp only [triangular,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨a,original,p,partialOk,t,doubleOk,diagOk⟩ := ok
    let v := (parity w (bit x j)).toNat
    have squareBit : v^2=v := by unfold v; cases parity w (bit x j) <;> decide
    have step : 2^(2*j)*v + (2^(j+1)*(low w x j*v)+low w x j^2) = low w x (j+1)^2 := by
      rw [low_succ,← show (parity w (bit x j)).toNat=v from rfl,Nat.pow_succ,
        show 2^(2*j)=(2^j)^2 by rw [←Nat.pow_mul];congr 1;omega]
      calc
        _ = low w x j ^ 2 + 2*low w x j*(2^j*v)+(2^j)^2*v := by ring
        _ = (low w x j+2^j*v)^2 := by rw [add_sq,Nat.mul_pow,squareBit]
    have bound : low w x (j+1)^2 < 2^(2*j+2) := by
      rw [show 2*j+2=(j+1)*2 by omega,Nat.pow_mul,Nat.pow_two,Nat.pow_two]
      exact Nat.mul_lt_mul_of_lt_of_lt (low_lt ..) (low_lt ..)
    have off := (addShift_sound doubleOk sat one).1
    rw [(partialWord_sound partialOk sat one).1,ih original] at off
    change value w t.bus=(2^(j+1)*(low w x j*v)+low w x j^2)%2^(2*j+2) at off
    rw [Nat.mod_eq_of_lt (by omega)] at off
    have diag := (addShift_sound diagOk sat one).1
    rw [singleton_value,off] at diag
    change value w r.bus=(2^(2*j)*v + _)%2^(2*j+2) at diag
    rwa [step,Nat.mod_eq_of_lt bound] at diag

end Ironwood.R1CS.Circuit.JoinSplit.BinaryWords
