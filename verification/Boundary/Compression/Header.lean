import Ironwood.Verifier.Recovery
import Security.Verifier
import Boundary.Compression.Oracle
import Mathlib.Tactic.GCongr
import Proofs.Transaction.Public.Packing
import Ironwood.Commitment.Layout

/-! Public statement binding before the first query using its chaining
value. The same raw-log safety event and backwards block reader protect
both a Merkle opening and this header. No second collision charge. -/
noncomputable section
namespace Ironwood.Boundary.Header
open Drift FiatShamir.Blake3 Commitment R1CS.Circuit.JoinSplit

-- The first entry squeeze joins the final two public words, basis word and Merkle digest.
def padded (x : Security.Public) (i : ℕ) : BitVec 64 :=
  if h : i < 26 then Public.pack x ⟨i,h⟩ else 0

def blocks (x : Security.Public) (root : Verifier.Recovery.FirstCommitment) (i : Fin 4) : Block :=
  LaneCodec.quad fun j =>
    let k := 8*i.val + 2*j.val
    if k = 26 then root.basis else if k = 28 then root.digest.1 else if k = 30 then root.digest.2 else
    padded x (k+1) ++ padded x k

def unpack (b : Fin 4 → Block) : Security.Public :=
  Public.unpack fun i =>
    let pair := LaneCodec.quad.symm (b ⟨i.val/8, by omega⟩) ⟨i.val%8/2, by omega⟩
    pair.extractLsb' (64 * (i.val%2)) 64

theorem unpack_blocks (x : Security.Public) (root : Verifier.Recovery.FirstCommitment) : unpack (blocks x root) = x := by
  refine Eq.trans (congrArg Public.unpack ?_) (Public.unpack_pack x)
  funext i
  simp only [blocks,Equiv.symm_apply_apply,
    ite_eq_right (show 8*(i.val/8)+2*(i.val%8/2) ≠ 26 by omega),
    ite_eq_right (show 8*(i.val/8)+2*(i.val%8/2) ≠ 28 by omega),
    ite_eq_right (show 8*(i.val/8)+2*(i.val%8/2) ≠ 30 by omega)]
  by_cases odd : i.val%2 = 1
  · simp only [odd,Nat.mul_one,BitVec.extractLsb'_append_eq_left,
      show 8*(i.val/8)+2*(i.val%8/2)+1 = i.val by omega,padded,dite_eq_left i.isLt]
  · simp only [show i.val%2 = 0 by omega,Nat.mul_zero,BitVec.extractLsb'_append_eq_right,
      show 8*(i.val/8)+2*(i.val%8/2) = i.val by omega,padded,dite_eq_left i.isLt]

def commitment (b : Block) : Verifier.Recovery.FirstCommitment := ⟨b.1.2,b.2⟩

def identify (bs : Fin 4 → Block) : Security.Public × Verifier.Recovery.FirstCommitment :=
  (unpack bs, commitment (bs 3))

theorem identify_blocks (x : Security.Public) (root : Verifier.Recovery.FirstCommitment) :
    identify (blocks x root) = (x,root) := by
  rw [identify,unpack_blocks]
  rfl

def flags (_ : ℕ) (last : Bool) : BitVec 32 := if last then 24 else 16

def prefixHash (domain : Digest) (x : Security.Public) (root : Verifier.Recovery.FirstCommitment) :=
  Blocks.hash flags domain 0 3 false (Fin.init (blocks x root))

def entry (domain : Digest) (x : Security.Public) (root : Verifier.Recovery.FirstCommitment) :=
  Blocks.hash flags domain 0 4 true (blocks x root)

def atKey (domain : Digest) (h : History) (q : Security.Key) :=
  (Blocks.read flags domain 0 h 3 false q.1).map fun bs => identify (Fin.snoc bs q.2.1)

def statement (domain : Digest) (h : History) (cv : Digest) :=
  (Blocks.read flags domain 0 h 4 true cv).map identify

/-- The first counter requested can be arbitrary. Its input supplies the last
two public words and root, even before the counter-zero query exists. -/
theorem at_query {h tail : History} {e : Entry Answer} {domain iv : Digest} {root : Verifier.Recovery.FirstCommitment}
    {x : Security.Public} (ok : Safe iv (h ++ [e] ++ tail))
    (run : (prefixHash domain x root).replay (h ++ [e] ++ tail) = some e.input.1)
    (msg : e.input.2.1 = blocks x root (Fin.last 3)) :
    atKey domain h e.input = some (x,root) := by
  have cut : h <+: h ++ [e] ++ tail := ⟨[e] ++ tail, by simp⟩
  have early := ok.pin (d := e.input.1) (.inl rfl)
  rw [atKey,Blocks.recover flags domain 0 ok cut early run,Option.map_some,msg,
    Fin.snoc_init_self,identify_blocks]

/-- Later calls using the counter-zero output also identify the pair. -/
theorem before_answer {h tail : History} {e : Entry Answer} {domain iv : Digest} {root : Verifier.Recovery.FirstCommitment}
    {x : Security.Public} (ok : Safe iv (h ++ [e] ++ tail))
    (run : (entry domain x root).replay (h ++ [e] ++ tail) = some e.input.1) :
    statement domain h e.input.1 = some (x,root) := by
  have cut : h <+: h ++ [e] ++ tail := ⟨[e] ++ tail, by simp⟩
  have early := ok.pin (d := e.input.1) (.inl rfl)
  rw [statement,Blocks.recover flags domain 0 ok cut early run,Option.map_some,identify_blocks]

def Late (l : History) : Prop :=
  ∃ (h tail : History) (e : Entry Answer) (domain : Digest) (root : Verifier.Recovery.FirstCommitment) (x : Security.Public),
    l = h ++ [e] ++ tail ∧
      (((prefixHash domain x root).replay l = some e.input.1 ∧
        e.input.2.1 = blocks x root (Fin.last 3) ∧ atKey domain h e.input ≠ some (x,root)) ∨
       ((entry domain x root).replay l = some e.input.1 ∧ statement domain h e.input.1 ≠ some (x,root)))

/-- One probability bound protects every candidate and every domain.
The attack may query arbitrary compression keys and output any public input. -/
theorem binding {v : Security.Verify} {u : Security.Setup} (limits : Security.VerifierLimits v u)
    {a : Security.Game (Security.Public × Security.Proof)} {q : ℕ} (cap : a.within q) :
    let n : ℝ := q + Security.verifierCalls
    (Raw.run v u a).prob (fun l _ => Late l) ≤ 2 * (n * (n+1)) / 2^256 := by
  let p := Raw.run v u a
  refine (p.prob_le_of_replay ?_).trans ((failure LaneCodec.iv p).trans ?_)
  · rintro l _ _ ⟨h,tail,e,domain,root,x,rfl,bad⟩ ok
    rcases bad with ⟨run,msg,miss⟩ | ⟨run,miss⟩
    · exact miss (at_query ok run msg)
    · exact miss (before_answer ok run)
  · apply Raw.cost limits cap Commitment.cost
    intro l hl
    have size : (l.length : ℝ) ≤ (q : ℝ) + Security.verifierCalls := by exact_mod_cast hl
    dsimp only [Commitment.cost]
    gcongr

end Ironwood.Boundary.Header
