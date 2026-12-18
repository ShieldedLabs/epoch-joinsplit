import Review.Sender.Batching

/-! The sender searches the verifier's masked trial keys. A failed tag
or an excluded value advances to the next nonce. Only the final nonce
goes on the wire. The maximum UInt64 is reserved by the verifier. -/
noncomputable section
namespace Review.InnerSender
open Drift Ironwood Boundary Inner InnerCheck Composition Check
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5000
set_option maxHeartbeats 350000

abbrev Nonce := Fin (2^64-1)

def tag (i : Fin 31) (j : Nonce) : Label :=
  ([UInt64.ofNat i.val],UInt64.ofNat j.val)

private theorem legal (j : Nonce) : (UInt64.ofNat j.val != 0xffffffffffffffff) = true := by
  rw [bne_iff_ne]
  intro eq
  have h := congrArg UInt64.toNat eq
  change j.val % 2^64 = 2^64-1 at h
  rw [Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem tag_injective {i k : Fin 31} {j l : Nonce} (eq : tag i j = tag k l) :
    i = k ∧ j = l := by
  obtain ⟨h,g⟩ := Prod.mk.inj eq
  have first := congrArg UInt64.toNat (List.cons.inj h).1
  have second := congrArg UInt64.toNat g
  change i.val % 2^64 = k.val % 2^64 at first
  change j.val % 2^64 = l.val % 2^64 at second
  simp only [Nat.mod_eq_of_lt (show i.val < 2^64 by omega),
    Nat.mod_eq_of_lt (show k.val < 2^64 by omega)] at first
  simp only [Nat.mod_eq_of_lt (show j.val < 2^64 by omega),
    Nat.mod_eq_of_lt (show l.val < 2^64 by omega)] at second
  exact ⟨Fin.ext first,Fin.ext second⟩

variable {A B : Type} (q : Ticket A) (i : Fin 31)

def search : List Nonce → Check Draw (Nonce × A)
  | [] => ⟨.done none⟩
  | j :: rest => ⟨.query (q.masked (tag i j)) fun raw =>
      match Attempts.decode raw with
      | none => (search rest).run
      | some x => .done (some (j,cast (q.answer zeroPads).symm x))⟩

def seek := search q i (List.finRange _)

private theorem castPass {U V : Type} (e : U = V) (h : History) (p : Check Draw U) (v : U)
    (ok : Pass h p v) : Pass h (cast (congrArg (Check Draw) e) p) (cast e v) := by
  subst V
  exact ok

theorem winner (active : q.visible.shape.2.1 ≠ 0) (h : History) (j : Nonce) (v : A)
    (ok : Pass h (seek q i) (j,v)) : Pass h (q.draw (tag i j)) v := by
  unfold seek at ok
  generalize List.finRange (2^64-1) = ids at ok
  induction ids with
  | nil => cases ok
  | cons k ks ih =>
    unfold Pass at ok
    rw [search,Algo.replay,Option.bind_eq_some_iff] at ok
    obtain ⟨raw,hit,ok⟩ := ok
    split at ok
    · exact ih ok
    · rename_i x dec
      simp only [Algo.replay,Option.some.injEq,Prod.mk.injEq] at ok
      obtain ⟨rfl,rfl⟩ := ok
      unfold Ticket.draw
      refine castPass (q.answer zeroPads).symm h (InnerCheck.draw (tag i k) q.key q.shape) x ?_
      erw [InnerCheck.draw,pass_bind]
      refine ⟨(),(pass_require _ _ _).mpr ?_,?_⟩
      · erw [ite_eq_right active]; exact legal _
      erw [pass_bind]
      exact ⟨raw,(pass_ask _ _ _).mpr hit,(pass_need _ _ _).mpr dec⟩

attribute [local irreducible] List.finRange

theorem uniqueBind (f : Nonce × A → Check Draw B) (free : Masked → Prop)
    (ready : ∀ j, free (q.masked (tag i j)))
    (next : ∀ (P : Masked → Prop), (∀ k, free k → (∀ j, k.publicKey.2 ≠ tag i j) → P k) →
      ∀ y, Sender.unique P (f y).run) :
    Sender.unique free (seek q i >>= f).run := by
  unfold seek
  have general (ids : List Nonce) (distinct : ids.Nodup)
      (avail : Masked → Prop) (ok : ∀ j ∈ ids, avail (q.masked (tag i j)))
      (tail : ∀ (P : Masked → Prop), (∀ k, avail k → (∀ j ∈ ids, k.publicKey.2 ≠ tag i j) → P k) →
        ∀ y, Sender.unique P (f y).run) :
      Sender.unique avail (search q i ids >>= f).run := by
    induction ids generalizing avail with
    | nil => trivial
    | cons j ids ih =>
      rw [List.nodup_cons] at distinct
      refine ⟨ok j List.mem_cons_self,fun raw => ?_⟩
      dsimp only
      split
      · apply ih distinct.2
        · intro k mem
          refine ⟨ok k (List.mem_cons_of_mem _ mem),fun eq => ?_⟩
          have e := (tag_injective (congrArg (fun m : Masked => m.publicKey.2) eq)).2
          exact distinct.1 (e ▸ mem)
        · intro P keep
          apply tail
          intro k hk ne
          exact keep k ⟨hk,fun eq => ne j List.mem_cons_self
            (congrArg (fun m : Masked => m.publicKey.2) eq)⟩
            (fun t ht => ne t (List.mem_cons_of_mem _ ht))
      · apply tail
        intro k hk ne
        exact ⟨hk,fun eq => ne j List.mem_cons_self (congrArg (fun m : Masked => m.publicKey.2) eq)⟩
  refine general (List.finRange (2^64-1)) (List.nodup_finRange (2^64-1)) free (fun j _ => ready j) ?_
  intro P keep
  exact next P fun k hk ne => keep k hk (fun j _ => ne j)

end Review.InnerSender
