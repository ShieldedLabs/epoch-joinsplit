import Boundary.Compression.Ancestry

/-! Every streaming channel state has a unique forward chain, even
when a prior strategy has interleaved unrelated or speculative calls.
Only counter zero changes the chaining value. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open DriftLab FiatShamir.Blake3 Ironwood.Commitment Channel
set_option maxHeartbeats 650000

def advances (k : Key) : Bool := decide (k.2.2.1 = 0)

variable {d : Digest} {f : Table} {s : State} {l : History}

inductive Forward (f : Table) (d : Digest) : Digest → List Key → Prop
  | start : Forward f d d []
  | step {k : Key} {ks} (prev : Forward f d k.1 ks) :
      Forward f d (f k).1 (ks ++ [k])

def Reached (f : Table) (d : Digest) (s : State) :=
  Forward f d s.cv (s.calls.filter advances)

theorem Forward.path {cv : Digest} {keys : List Key} (line : Forward f d cv keys)
    (seen : ∀ k ∈ keys, l.lookup k = some (f k)) : Path d l cv keys := by
  induction line with
  | start => exact .start
  | @step k ks _ ih =>
    exact .step (ih fun j hj => seen _ (List.mem_append_left _ hj)) (seen k (by simp))

namespace Reached

theorem init (f : Table) (d : Digest) : Reached f d (empty d) := .start

theorem compressed (line : Reached f d s) : Reached f d (compressBuffer f s) := by
  unfold Reached compressBuffer resume empty
  simp only [List.filter_append]
  exact Forward.step (k := input s) line

theorem room_eq (line : Reached f d s) : Reached f d (room f s) := by
  unfold room
  split
  · exact line.compressed
  · exact line

theorem absorb_eq (line : Reached f d s) (xs : Bytes) : Reached f d (absorb f s xs) := by
  induction xs generalizing s with
  | nil => exact line
  | cons x xs ih => exact ih (s := feed f s x) line.room_eq

theorem prepare_eq (line : Reached f d s) (bits : ℕ) : Reached f d (prepare f s bits) := by
  unfold prepare
  split
  · exact line.compressed
  · exact line

def squeeze (f : Table) (s : State) (bits : ℕ) (nonce : BitVec 64) (rest : List ℕ) :=
  let b := block s bits nonce
  empty (f (FieldStream.key b 0)).1 (s.calls ++ squeezeKeys b (0 :: rest))

theorem squeeze_eq (line : Reached f d s) (bits : ℕ) (nonce : BitVec 64) {rest : List ℕ}
    (valid : ∀ i ∈ rest, 0 < i ∧ i < 2^64) : Reached f d (squeeze f s bits nonce rest) := by
  let b := block s bits nonce
  have skip : (squeezeKeys b rest).filter advances = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro k mem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    obtain ⟨pos,fits⟩ := valid i hi
    change decide (BitVec.ofNat 64 i = 0) ≠ true
    rw [ne_eq,decide_eq_true_eq]
    intro bad
    have eq := congrArg BitVec.toNat bad
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits] at eq
    change i = 0 at eq
    omega
  change Forward f d (f (FieldStream.key b 0)).1
    ((s.calls ++ (FieldStream.key b 0 :: squeezeKeys b rest)).filter advances)
  rw [List.filter_append,List.filter_cons,skip]
  exact Forward.step (k := FieldStream.key b 0) line

theorem path {m : History} {extra : List Key} (line : Reached f d s)
    (ok : Sampling.Consistent f m) (cut : Channel.log f m (s.calls ++ extra) <+: l) :
    Path d l s.cv (s.calls.filter advances) := by
  apply Forward.path line
  intro k mem
  obtain ⟨t,rfl⟩ := cut
  rw [Log.lookup_append,Channel.logged f ok (List.mem_append_left _ (List.mem_filter.mp mem).1)]
  rfl

theorem before {m t : History} {e : DriftLab.Entry Answer} {extra : List Key}
    (line : Reached f d s) (ok : Sampling.Consistent f m)
    (cut : Channel.log f m (s.calls ++ extra) <+: l ++ [e] ++ t)
    (current : e.input.1 = s.cv) (good : ¬Entry.Bad d (l ++ [e] ++ t)) :
    ancestry l e.input.1 = (d,s.calls.filter advances) ∧
    (s.calls.filter advances).Sublist (l.map DriftLab.Entry.input) := by
  have path := Reached.path line ok cut
  rw [← current] at path
  exact path.before good

end Reached
end Ironwood.Boundary.Simulator
