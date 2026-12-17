import Boundary.Compression.BridgeOffers

/-! Sizing and unpacking the raw counter families for outer probes,
fold trials and link trials. The high tag bits, the unused low bits
and the unused field suffix partition each family exactly. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open DriftLab Security FieldStream Ironwood.Inner Binary Folding
open scoped Classical
set_option maxHeartbeats 540000
set_option maxRecDepth 5300
set_option synthInstance.maxSize 5000

structure Split (A : Type) where
  more : ℕ
  rest : Type
  iso : Batch more ≃ A × rest
  local_bits : Local iso

namespace Split
variable {A B : Type}

def map (s : Split A) (e : A ≃ B) : Split B where
  more := s.more
  rest := s.rest
  iso := s.iso.trans (Equiv.prodCongr e (Equiv.refl _))
  local_bits := by
    intro y r u i eq
    exact s.local_bits (e.symm y) r u i eq

def read (s : Split A) (f : Channel.Table) (b : Block) :=
  (s.iso (stream f b s.more)).1

def plainMore (k : ℕ) := (2*k+3)/8
def workMore (k : ℕ) := (2*k+4)/8

theorem minimal_plain (k n : ℕ) : plainMore k ≤ n ↔ k*2 ≤ 4+n*8 := by
  unfold plainMore; omega

theorem minimal_work (k n : ℕ) : workMore k ≤ n ↔ k*2 ≤ 3+n*8 := by
  unfold workMore; omega

def plain (k : ℕ) : Split (Fin k → GF128) :=
  let n := plainMore k
  let extra := 4+n*8-k*2
  have size : 4+n*8 = k*2+extra := (Nat.add_sub_of_le ((minimal_plain k n).mp le_rfl)).symm
  ⟨n,_,untagged size,untagged_local size⟩

def tagged (bits k : ℕ) (fit : bits ≤ 64) : Split (Fin (2^bits) × (Fin k → GF128)) :=
  let n := workMore k
  let extra := 3+n*8-k*2
  have size : 3+n*8 = k*2+extra := (Nat.add_sub_of_le ((minimal_work k n).mp le_rfl)).symm
  ⟨n,_,workFields fit size,work_local fit size⟩

def points (m n count : ℕ) : Split (Fin count → Point GF128 m n) :=
  (plain (count*(n+m))).map <|
    (Equiv.arrowCongr (finProdFinEquiv (m := count) (n := n+m)).symm (Equiv.refl _)).trans <|
    (Equiv.curry _ _ _).trans <| Equiv.arrowCongr (Equiv.refl _) (Entry.split n m)

theorem point_order {m n count : ℕ} (f : Channel.Table) (b : Block) (j : Fin count) :
    (points m n count).read f b j = Entry.split n m (fun i =>
      (plain (count*(n+m))).read f b ⟨j.val*(n+m)+i.val,by
        have lt := Nat.mul_le_mul_right (n+m) j.isLt
        rw [Nat.succ_mul] at lt
        omega⟩) := by
  change Entry.split n m (fun i =>
    (plain (count*(n+m))).read f b (finProdFinEquiv (j,i))) = _
  apply congrArg (Entry.split n m)
  funext i
  apply congrArg ((plain (count*(n+m))).read f b)
  apply Fin.ext
  simp [finProdFinEquiv, Nat.mul_comm,Nat.add_comm]

def probes (s : Shape) (n : ℕ) : Split (Points GF128 s n) :=
  points s.m n (s.fresh n)

def count (s : Shape) : ℕ → ℕ
  | 0 => 1
  | n+1 => s.fresh (n+1)+1

def foldFields (s : Shape) : (n : ℕ) →
    (Fin (count s n) → GF128) ≃ GF128 × Weights GF128 n (s.fresh n)
  | 0 => { toFun := fun u => (u (0 : Fin 1),())
           invFun := fun p _ => p.1
           left_inv := fun u => funext fun j => by fin_cases j; rfl
           right_inv := fun _ => rfl }
  | _+1 => (Fin.consEquiv (fun _ => GF128)).symm

def fold (s : Shape) (fit : s.workBits ≤ 64) (n : ℕ) : Split (Coins GF128 s n) :=
  (tagged s.workBits (count s n) fit).map (Equiv.prodCongr (Equiv.refl _) (foldFields s n))

theorem tag (s : Shape) (fit : s.workBits ≤ 64) (n : ℕ) (f : Channel.Table) (b : Block) :
    ((fold s fit n).read f b).1.val = 0 ↔
      (Verifier.Query.eight (f (key b 0)) 7).val < 2^(64-s.workBits) :=
  divide_zero fit _

def link (a b j : ℕ) :
    Split (Fin (2^13) × ((Fin a ⊕ Fin b ⊕ Fin j) → GF128)) :=
  (tagged 13 (a+(b+j)) (by decide)).map (Equiv.prodCongr (Equiv.refl _)
    (Equiv.arrowCongr ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).symm
      (Equiv.refl _)))

end Split
end Ironwood.Boundary.Simulator
