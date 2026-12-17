module
public import Ironwood.Inner.Tower
public import Ironwood.Commitment.TreeLog
public import Ironwood.Commitment.Layout
public import Mathlib.RingTheory.Polynomial.Basic

/-!
A bound on the size of a straight-line circuit. Each wire is named by
its value on *all* inputs X. A derivation is one fixed network for those
inputs. Constants, projections and fan-out are free. A product or static
array bundles wires. There is no gate for applying an arbitrary function.

A switch selects one of two already computed scalars.
The only variable-address memory is a read-only reverse index built over
the compression log. Arithmetic prices are abstract units. In particular
a field multiply-add and a field inverse each cost one. Polynomials
are just static coefficient arrays. They have no arithmetic gates.
-/
@[expose] public section
noncomputable section
namespace Review
open Ironwood Ironwood.Inner DriftLab.FiatShamir.Blake3 Polynomial
open scoped Classical

abbrev F := GF128
abbrev Poly := Polynomial F
abbrev Bank (X : Type) := Set (Σ A : Type, X → A)
variable {X : Type}

def wire {A : Type} (f : X → A) : Σ T : Type, X → T := ⟨A,f⟩
def Fits (d : ℕ) (p : X → Poly) := ∀ x, (p x).natDegree ≤ d

-- Switching large tables at unit cost would allow an exponential ROM.
inductive Scalar : Type → Prop where
  | count : Scalar ℕ
  | field : Scalar F

-- In every rule, g is the current wire bank and log is the read-only log.
inductive Cost (log : X → Commitment.History) :
    Bank X → {A : Type} → (X → A) → ℕ → Prop where
  -- Cost log g f n means that the wires in g suffice to compute f within n units.
  | input {f : X → A} : wire f ∈ g → Cost log g f 0
  | fixed (a : A) : Cost log g (fun _ => a) 0
  | pad {f : X → A} : Cost log g f n → n ≤ m → Cost log g f m
  -- Compute f once. The rest of the circuit can reuse its wire.
  | save {f : X → A} {h : X → B} :
      Cost log g f n → Cost log (insert (wire f) g) h m → Cost log g h (n+m)
  | pair {f : X → A} {h : X → B} :
      Cost log g f n → Cost log g h m → Cost log g (fun x => (f x,h x)) (n+m)
  | fst {f : X → A × B} : Cost log g f n → Cost log g (fun x => (f x).1) n
  | snd {f : X → A × B} : Cost log g f n → Cost log g (fun x => (f x).2) n
  -- Build every entry. Reading a fixed index later is free.
  | tab {I : Type} [Fintype I] {f : X → I → A} :
      (∀ i, Cost log g (fun x => f x i) n) → Cost log g f (Fintype.card I*n)
  | atIdx {I : Type} {f : X → I → A} (i : I) : Cost log g f n → Cost log g (fun x => f x i) n
  -- Both branches are built. The selector chooses one scalar.
  | mux {p : X → Prop} {f h : X → A} :
      Scalar A → Cost log g p k → Cost log g f n → Cost log g h m →
      Cost log g (fun x => if p x then f x else h x) (k+n+m+1)
  | and {p q : X → Prop} : Cost log g p n → Cost log g q m → Cost log g (fun x => p x ∧ q x) (n+m+1)
  | neg {p : X → Prop} : Cost log g p n → Cost log g (fun x => ¬p x) (n+1)
  -- One field multiply-add costs one unit beyond its inputs.
  | fma {a b c : X → F} :
      Cost log g a n → Cost log g b m → Cost log g c k →
      Cost log g (fun x => a x * b x + c x) (n+m+k+1)
  | eq {a b : X → F} : Cost log g a n → Cost log g b m → Cost log g (fun x => a x = b x) (n+m+1)
  | unpush {p : X → DriftLab.Binary.Path F b (j+1)} {r : X → F} :
      Cost log g (fun x => (p x).push (r x)) n → Cost log g (fun x => (p x,r x)) n
  | inv {a : X → F} : Cost log g a n → Cost log g (fun x => (a x)⁻¹) (n+1)
  | coeff {p : X → Poly} (i : ℕ) : Cost log g p n → Cost log g (fun x => (p x).coeff i) n
  -- A polynomial is a bounded array. Its coefficients must all be computed.
  | array {p : X → Poly} : Fits d p →
      (∀ i ≤ d, Cost log g (fun x => (p x).coeff i) n) → Cost log g p ((d+1)*n)
  | succ {a : X → ℕ} : Cost log g a n → (∀ x, a x < 2^32) →
      Cost log g (fun x => a x + 1) (n+1)
  | le {a b : X → ℕ} : Cost log g a n → Cost log g b m →
      (∀ x, a x < 2^32 ∧ b x < 2^32) → Cost log g (fun x => a x ≤ b x) (n+m+1)
  -- Follow 256 digest bits in the index. Return a hit flag and a producer.
  | lookup {a : X → Digest} : Cost log g a n →
      Cost log g (fun x =>
        let hit := Commitment.producer (Commitment.treeLog (log x)) (a x)
        (hit.isSome = true, hit.getD default)) (n+256)
  | pack {a : X → BitVec 128} : Cost log g a n →
      Cost log g (fun x => Commitment.LaneCodec.bits.symm (a x)) (n+1)
  | bit {a : X → F} (i : ℕ) : Cost log g a n →
      Cost log g (fun x => (Commitment.LaneCodec.bits (a x)).getLsbD i) (n+1)
  -- Comparing two k-bit words costs k units beyond their inputs.
  | wordEq {a b : X → BitVec k} : Cost log g a n → Cost log g b m →
      Cost log g (fun x => a x = b x) (n+m+k)

end Review
