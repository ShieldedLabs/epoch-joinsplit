import Boundary.Compression.InnerRounds

/-! Compose the packet, skip, sumcheck, mix and Frobenius replays.
Each stage uses the verifier's state obtained from the preceding stages. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open Drift Ironwood.Inner Ironwood.Composition Ironwood.Privacy FieldStream
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 5000

namespace Sequence
variable (t : InnerTape) (h : Online.Log) (s : Online.Stamp) (p : Online.EntryPin)

def packet (b : Block) :=
  Follows t h s p (fun _ => .query Round.init.query
    (fun y => .done ((),full gf128FriendlyPrefix (s := 10) (t := 4) y))) [label b]

structure Blocks where
  initial : Block
  skip : Block
  step : ℕ → Block
  mix : Block
  frob : ℕ → Block

def Blocks.labels (b : Blocks) :=
  [label b.initial,label b.skip] ++ (names b.step 21 ++ [label b.mix]) ++ names b.frob 7

theorem Blocks.count (b : Blocks) : b.labels.length = 31 := by simp [labels]

variable (I : Circuit) (cipher : Pads)

def skipKey (m : Pads) : Round .skip :=
  .skip (((),full gf128FriendlyPrefix t.high),m.skip)

def mixing (m : Pads) : Round .mix := .mix (t.terminal I m) (m.a,m.b)

structure Played (b : Blocks) : Prop where
  high : packet t h s p b.initial
  skip : Receipt t h s p b.skip (fun w => skipKey t (cipher.unmask w))
  sum : sc t h s p b.step 21 (fun w => t.start (cipher.unmask w))
    (fun w => (cipher.unmask w).rounds)
  mix : Receipt t h s p b.mix (fun w => mixing t I (cipher.unmask w))
  switch : frob t h s p b.frob 7
    (fun w => Frobenius.start gf128TraceBasis (t.functional I (cipher.unmask w)))
    (fun w => (cipher.unmask w).frob)

abbrev part := Ironwood.BinaryR1CS.skip I InnerTape.fixed gf128Grid.nodes
  (reply Unit GF128 N 10 4 closed)
abbrev mixPart := Ironwood.BinaryR1CS.batch I InnerTape.fixed gf128Grid.nodes
  (reply Unit GF128 N 10 4 closed)
abbrev sumPart := (Sumcheck.plain (src I) InnerTape.replies).compose (mixPart I)
abbrev lastPart := Frobenius.protocol gf128TraceBasis InnerTape.fixed (Ironwood.BinaryR1CS.publicHolds I)
  InnerTape.switchOracle

variable {t h s p I cipher} {b : Blocks}

theorem Played.play (r : Played t h s p I cipher b) :
    Follows t h s p (fun w => (inner I InnerTape.fixed closed).reduce ()
      (cipher.unmask w).wire) b.labels := by
  have high : Follows t h s p _ _ := r.high
  have skip := r.skip.follows (fun w z =>
    Ironwood.BinaryR1CS.advance (p := 17) (t := 4) gf128Grid.nodes
      (((),full gf128FriendlyPrefix t.high),(cipher.unmask w).skip) z.val)
  have introPart := high.bind (fun w x => (part I).reduce x (cipher.unmask w).skip) skip
  have steps := steps_follow I _ _ _ r.sum
  have mix := r.mix.follows (fun w y => Ironwood.BinaryR1CS.transpose I gf128Grid.nodes
    (t.terminal I (cipher.unmask w)) ((cipher.unmask w).a,(cipher.unmask w).b) y)
  have sum := steps.bind (fun w x =>
    (mixPart I).reduce x ((cipher.unmask w).a,(cipher.unmask w).b)) mix
  have first := introPart.bind (fun w x => (sumPart I).reduce x
    (((),(cipher.unmask w).rounds),(cipher.unmask w).a,(cipher.unmask w).b)) sum
  have sw := switch_follow I _ _ _ r.switch
  have last := sw.bind (fun _ y => .done (Frobenius.result y)) (Follows.done _)
  rw [List.append_nil] at last
  exact first.bind (fun w y => (lastPart I).reduce y (cipher.unmask w).frob) last

theorem Played.replays {sel : Select} {l : Speculation.RawLog} {c : Codec} {d : Security.Digest}
    (r : Played t h s p I cipher b)
    (walk : Walk (dispatch d sel) l h c) (safe : Labeled sel) :
    Replays I (Outer.Family.slice h (.inner s p)) (t.plan I cipher) b.labels := by
  apply Follows.replays _ walk safe
  simp only [inner,public_reduction I (fixed 0) closed InnerTape.fixed]
  exact r.play

end Sequence

theorem Matched.packet {t : InnerTape} {f : Channel.Table} {d cv : Security.Digest} {r : Verifier.Recovery.FirstCommitment}
    {x : Security.Public} {v : Entry.Values} {n : BitVec 64}
    {l : Speculation.RawLog} {h : Online.Log}
    (entry : Matched f d x r v n l h (some (cv,points f d x r,t.high)))
    (small : n.toNat < 2^64-1) :
    Sequence.packet t h (branch f d x r l) (pin (points f d x r) v) (Entry.child f d x r v n) := by
  let b := Entry.child f d x r v n
  have eq : b = Channel.block ⟨b.1,Entry.answerTail v,[]⟩ 5 n := by
    simp only [Channel.block,show (5 : ℕ) > 0 by decide,ite_true,Entry.answer_tail]
    rfl
  have legal : (label b).2 ≠ 0xffffffffffffffff := by
    rw [eq,label_nonce _ (by decide)]
    intro same
    exact Nat.ne_of_lt small (congrArg UInt64.toNat same)
  obtain ⟨z,seen,pass,_⟩ := entry.trial
  rw [Outer.Family.lookup] at seen
  have decoded : Attempts.decode (Entry.trial z (label b)) = some t.high := by
    obtain ⟨u,used,ok⟩ := Option.map_eq_some_iff.mp pass.symm
    exact used.trans (congrArg some (congrArg (fun y => y.2.2) ok))
  refine Plays.step (masked b) (Entry.trial z (label b)) (label b) seen (fun _ => rfl)
    (fun _ => legal_round .init legal) (fun _ => t.high) (fun _ => decoded)
    (fun _ y => .done ((),full gf128FriendlyPrefix (s := 10) (t := 4) y))
    (Plays.done _)

end Ironwood.Boundary.Simulator
