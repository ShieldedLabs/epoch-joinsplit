import Boundary.EntryBytes
import Boundary.Recovery

/-! The first table needs the final public log, not privately pre-sampled
challenge groups. Parser failure gives no entry. Missing lookups use a
fixed default, proved unreachable for every coordinate used on replay. -/
noncomputable section
namespace Ironwood.Boundary.Entry
open DriftLab FiatShamir.Blake3 Ironwood.Commitment Verifier
open scoped Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 6000

def nonce (a : Recovery.Frame) : BitVec 64 := (a.nonces 0).toBitVec.setWidth 64

theorem nonce_lt (a : Recovery.Frame) : (nonce a).toNat < 2^16 := by
  rw [nonce,BitVec.toNat_setWidth_of_le (by decide)]
  exact BitVec.isLt _

def data (f : Channel.Table) (d : Digest) (x : Security.Public) (a : Recovery.Frame) :
    EntryData :=
  ⟨a.root,(entrySplit (FieldStream.stream f (parent f d x a.root) 10)).2.1,
    fun i => Recovery.value (a.answers i)⟩

def reader (domain : Security.Setup → Digest) : ReadEntry := fun u x π h =>
  (Recovery.parse (words x) π).map (data (table h) (domain u) x)

def trace (f : Channel.Table) (d : Digest) (x : Security.Public) (a : Recovery.Frame) :=
  calls f d x a.root a.answers (nonce a)

theorem read_eq (domain : Security.Setup → Digest) {u : Security.Setup}
    {x : Security.Public} {π : Security.Proof} {a : Recovery.Frame}
    (parsed : Recovery.parse (words x) π = some a)
    {f : Channel.Table} {l h : History} (ok : Sampling.Consistent f l)
    (cut : Channel.log f l (trace f (domain u) x a) <+: h) :
    reader domain u x π (Raw.history h) = some (data f (domain u) x a) := by
  have eq := (read_points f (domain u) x a.root a.answers (nonce a) ok cut).2
  rw [reader,parsed,Option.map_some]
  unfold data
  rw [eq]

/-- The output and log of the online game determine both the prefix
available at every first call and the data available to the decoder.
The cut can be followed by further verifier and observer queries. -/
theorem transition (domain : Security.Setup → Digest) {u : Security.Setup}
    {x : Security.Public} {π : Security.Proof} {a : Recovery.Frame}
    (parsed : Recovery.parse (words x) π = some a)
    {f : Channel.Table} {l : History} (ok : Sampling.Consistent f l) :
    let d := domain u
    let xs := publicBytes (words x) ++ rootBytes a.root
    let ys := fields (answers a.answers)
    let g := game (nonce a) d xs ys
    let z := Table.play f (Raw.program g) l
    g.within 19 ∧ z = (Channel.log f l (trace f d x a),(run (nonce a) f d xs ys).2) ∧
    ∀ h, z.1 <+: h →
      reader domain u x π (Raw.history h) = some (data f d x a) ∧
      (¬Bad d h → Bound f d x a.root a.answers (nonce a) h) := by
  dsimp only
  rw [public_eq,fields_eq,play _ _ _ _ _ ok]
  rw [← calls,← show trace f (domain u) x a =
    calls f (domain u) x a.root a.answers (nonce a) from rfl]
  refine ⟨?_,rfl,?_⟩
  · have hx := header_len x a.root
    have hy := answer_len a.answers
    generalize headerBytes x a.root = xs at hx ⊢
    generalize answerBytes a.answers = ys at hy ⊢
    exact within _ _ xs ys hx hy
  intro h cut
  dsimp only at cut
  constructor
  · exact read_eq domain (u := u) (f := f) (l := l) (h := h) parsed ok cut
  unfold trace at cut
  exact binding f (domain u) x a.root a.answers (nonce a) (l := l) (h := h) ok cut

end Ironwood.Boundary.Entry
