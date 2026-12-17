import Boundary.Compression.Sampling

/-! The channel consumes bytes in wire order. Only a full block followed by
more input is absorbed immediately. A tagged squeeze has room for 56 bytes.
The trace includes repeats, while the security log records first calls. -/
noncomputable section
namespace Ironwood.Boundary.Channel
open Ironwood.Security Ironwood.Verifier.Query

abbrev Bytes := List (BitVec 8)
abbrev Table := Key → Answer

def u32 (xs : Bytes) (i : ℕ) : BitVec 32 :=
  xs[4*i+3]?.getD 0 ++ xs[4*i+2]?.getD 0 ++ xs[4*i+1]?.getD 0 ++ xs[4*i]?.getD 0

def limb (xs : Bytes) (i : ℕ) : Limb :=
  Fin.ofNat _ ((u32 xs (2*i)).toNat ||| ((u32 xs (2*i+1)).toNat <<< 32))

def seed (xs : Bytes) : Digest :=
  (halves.symm (limb xs 0,limb xs 1), halves.symm (limb xs 2,limb xs 3))

def pack (xs : Bytes) := eight.symm fun i => limb xs i.val

def tagged (xs : Bytes) (nonce : BitVec 64) :=
  eight.symm fun i => if i.val = 7 then nonce.toFin else limb xs i.val

structure State where
  cv : Digest
  pending : Bytes
  calls : List Key

def empty (cv : Digest) (calls : List Key := []) : State := ⟨cv,[],calls⟩

variable (f : Table)

def input (s : State) : Key := (s.cv,pack s.pending,0,64,16)

def resume (s : State) (a : Answer) := empty a.1 (s.calls ++ [input s])

def compressBuffer (s : State) : State := resume s (f (input s))

def room (s : State) := if s.pending.length = 64 then compressBuffer f s else s

def feed (s : State) (x : BitVec 8) : State :=
  let r := room f s
  { r with pending := r.pending ++ [x] }

def absorb (s : State) (xs : Bytes) := xs.foldl (feed f) s

theorem append (s : State) (xs ys : Bytes) :
    absorb f s (xs ++ ys) = absorb f (absorb f s xs) ys := List.foldl_append

theorem chunk (s : State) (xs : Bytes) (fit : s.pending.length + xs.length ≤ 64) :
    absorb f s xs = {s with pending := s.pending ++ xs} := by
  induction xs generalizing s with
  | nil => simp [absorb]
  | cons x xs ih =>
    rw [List.length_cons] at fit
    have space : s.pending.length ≠ 64 := by omega
    change absorb f (feed f s x) xs = _
    rw [ih]
    · simp [feed,room,space]
    · simp [feed,room,space]; omega

theorem refill (s : State) (xs : Bytes) (more : xs ≠ []) :
    absorb f s xs = absorb f (room f s) xs := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have once : room f (room f s) = room f s := by
      by_cases full : s.pending.length = 64
      · simp [room,compressBuffer,resume,full,empty]
      · simp [room,full]
    simp [absorb,feed,once]

def prepare (s : State) (bits : ℕ) :=
  if bits > 0 ∧ s.pending.length > 56 then compressBuffer f s else s

def block (s : State) (bits : ℕ) (nonce : BitVec 64) : Counters.Block :=
  (s.cv,if bits > 0 then tagged s.pending nonce else pack s.pending)

def squeezeKeys (b : Counters.Block) (calls : List ℕ) : List Key :=
  calls.map fun i => (b.1,b.2,BitVec.ofNat 64 i,64,24)

theorem full (cv : Digest) (calls : List Key) (a rest : Bytes)
    (ha : a.length = 64) (more : rest ≠ []) :
    let q : Key := (cv,pack a,0,64,16)
    absorb f (empty cv calls) (a ++ rest) =
      absorb f (empty (f q).1 (calls ++ [q])) rest := by
  rw [append,chunk f (empty cv calls) a (by simp [empty,ha]),refill _ _ _ more]
  simp [room,empty,ha,compressBuffer,resume,input]

/-- Both entry boundaries have three full blocks. The tail is 16 + 32
bytes at entry and 32 bytes before the initial inner nonce. Neither
preparing the draw nor splitting these messages adds a compression. -/
theorem three_blocks (cv : Digest) (calls : List Key) (a b c tail : Bytes)
    (ha : a.length = 64) (hb : b.length = 64) (hc : c.length = 64)
    (more : tail ≠ []) (fit : tail.length ≤ 56) (bits : ℕ) :
    let q₀ : Key := (cv,pack a,0,64,16)
    let q₁ : Key := ((f q₀).1,pack b,0,64,16)
    let q₂ : Key := ((f q₁).1,pack c,0,64,16)
    prepare f (absorb f (empty cv calls) (a ++ b ++ c ++ tail)) bits =
      ⟨(f q₂).1,tail,calls ++ [q₀,q₁,q₂]⟩ := by
  simp only [List.append_assoc]
  rw [full _ _ _ _ _ ha (by simp [more]),full _ _ _ _ _ hb (by simp [more]),
    full _ _ _ _ _ hc more,chunk _ _ _ (by simp [empty]; omega)]
  simp [empty,prepare,Nat.not_lt_of_ge fit]

end Ironwood.Boundary.Channel
