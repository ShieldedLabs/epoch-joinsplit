import Review.Once
import RankFree.Suffix

/-! Honest RSM4 folding. A point is checked when it arrives. A fold
compares only the heads retired into the running claim by its predecessor.
The last fold hands those heads to the next stage. -/
noncomputable section
namespace Review.LinkShear
open DriftLab Binary Folding Ironwood Outer Boundary Online Check
open Commitment.Projection
open scoped Classical
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5500
set_option maxHeartbeats 500000

variable {s : Shape} {m n k : ℕ} {D : Type} (O : D → Type)

/-- All three stages have at least as many column bits as checked bits. -/
def suffix (width : ℕ) (p : Fin k → Point F m n) :=
  ∀ i (j : Fin m), m ≤ j.val + width → (p i).2 j ≠ 1

def heads (p : Fin k → Point F m n) : List F :=
  List.ofFn fun i => if h : 0 < n+m then Fin.append (p i).1 (p i).2 ⟨0,h⟩ else 0

def outgoing (x : State F s 0) :=
  heads (fun i => (x.anchors i).point) ++ heads (fun i => (x.fresh i).point)

variable (width : ℕ) (ids : List (Nonce s))

def rounds : (n : ℕ) → State F s n → Table F s.m n → List F →
    Check (Outer.Answer F s O) (Sender.Result s n)
  | 0, x, t, _ => pure ⟨(),x,t⟩
  | n+1, x, t, pending => do
    let a := Wire.header x t
    let p ← ask (O := Outer.Answer F s O) (.probes x a.packet default)
    require (suffix width p)
    let e := answer p t
    let (i,r,w) ← Sender.work O ids x a.packet p e
    require (r ≠ 0 ∧ r ≠ 1 ∧ r ∉ pending)
    let y := advance x a.packet p e (0,r,w)
    let rest ← rounds n y (fold r t) (heads p)
    pure ⟨(⟨⟨a,e,i⟩,default⟩,rest.message),rest.exit,rest.column⟩

theorem forget (l : Log (Outer.Answer F s O)) (x : State F s n) (t : Table F s.m n)
    (pending : List F) (out : Sender.Result s n)
    (nz : coefficient x.path ≠ 0)
    (ok : Pass l (rounds O width ids n x t pending) out) :
    Pass l (Sender.rounds O ids n x t) out ∧ coefficient out.exit.path ≠ 0 := by
  induction n generalizing pending with
  | zero =>
    rw [rounds,pass_pure] at ok
    subst out
    exact ⟨rfl,nz⟩
  | succ n ih =>
    rw [rounds] at ok
    simp only [pass_bind,pass_require,pass_pure] at ok
    obtain ⟨p,asked,_,_,⟨i,r,w⟩,won,_,⟨_,one,_⟩,rest,sent,rfl⟩ := ok
    let a := Wire.header x t
    let e := answer p t
    have clean := mul_ne_zero nz (sub_ne_zero.mpr (Ne.symm one))
    obtain ⟨played,good⟩ := ih (advance x a.packet p e (0,r,w)) (fold r t) (heads p) rest clean sent
    rw [Sender.rounds]
    simp only [pass_bind,pass_pure]
    exact ⟨⟨p,asked,(i,r,w),won,rest,played,rfl⟩,good⟩

theorem guardOnce {Q A : Type} {R : Q → Type} (p : Prop) [Decidable p]
    (f : Unit → Check R A) (free : Q → Prop)
    (h : Sender.unique free (f ()).run) :
    Sender.unique free (require p >>= f).run := by
  change Sender.unique _ (Check.bind (require p) f).run
  unfold Check.bind require
  split
  · exact h
  · trivial

theorem uniqueRounds (distinct : ids.Nodup)
    (x : State F s n) (t : Table F s.m n) (pending : List F)
    (free : Outer.Key F s D → Prop)
    (ready : ∀ k i, Outer.level k = some i → i < n → free k) :
    Sender.unique free (rounds O width ids n x t pending).run := by
  induction n generalizing free pending with
  | zero => trivial
  | succ n ih =>
    rw [rounds]
    refine ⟨ready _ n rfl (by omega),fun p => ?_⟩
    apply guardOnce
    let a := (Wire.header x t).packet
    let e := answer p t
    apply Sender.trials (Sender.closeKey x a p e) (O := Outer.Answer F s O)
      (m := 2^s.workBits) (fun _ => Equiv.refl (Coins F s n))
      ids _ _ (distinct.map (Sender.distinctClose x a p e))
    · intro i _
      exact ⟨ready _ n rfl (by omega),nofun⟩
    rintro available keep ⟨i,u,w⟩
    apply guardOnce
    apply Sender.finish
    apply ih
    intro k j eq lt
    apply keep
    · refine ⟨ready _ _ eq (by omega),?_⟩
      rintro rfl
      simp [Outer.level] at eq
      omega
    · intro mem
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
      simp [Sender.closeKey,Outer.level] at eq
      omega

end Review.LinkShear
