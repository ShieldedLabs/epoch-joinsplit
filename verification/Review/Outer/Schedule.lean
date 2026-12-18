import Review.Outer.Prove

/-! A sender can try all available nonces. Distinct nonces have distinct
keys, and entries, positions, mixing and fold keys are disjoint. -/
noncomputable section
namespace Review.Sender
open Drift Folding Ironwood Boundary Check Online Outer Inner
open Review.OuterProof
open scoped Classical
set_option maxRecDepth 6000
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 900000

private theorem guarded {Q A : Type} {O : Q → Type} (p : Prop) [Decidable p]
    (f : Unit → Check O A) (ok : unique (fun _ => True) (f ()).run) :
    unique (fun _ => True) (require p >>= f).run := by
  change unique _ (Check.bind (require p) f).run
  unfold Check.bind require
  split
  · exact ok
  · trivial

variable (ids : List Link.Trial) (distinct : ids.Nodup)
include distinct

theorem uniqueNext {s : Schedule} {b : Shape} (layout : Split s b) (u : TableAt s)
    (tree : Tree s.logN) (r : Stage s) (nonces : List (Nonce b)) (ok : nonces.Nodup) :
    unique (fun _ => True) (next layout u tree r ids nonces).run := by
  unfold next
  apply guarded
  refine ⟨trivial,fun points => ?_⟩
  let pin : Link.Context GF128 s.shape b :=
    (r.exit,⟨points,fun i => Binary.eval (points i) (layout r.column)⟩)
  apply trials (O := transition s b) (fun k => .outside (.positions pin k))
    (m := 2^queryBits) (fun _ => Equiv.refl (Link.Reservation s.Position s.queries)) ids
  · exact distinct.map (by intro i j e; cases e; rfl)
  · exact fun _ _ => ⟨trivial,nofun⟩
  rintro avail keep ⟨i,pos,tape⟩
  let z : Link.Opened GF128 s.Position s.shape b s.queries := ⟨pin,i.1,0,pos⟩
  apply trials (O := transition s b) (fun k => .outside (.weights z k))
    (m := 2^13) (fun _ => Equiv.refl (Link.Mix z)) ids
  · exact distinct.map (by intro i j e; cases e; rfl)
  · intro j _
    apply keep (.outside (.weights z j)) ⟨trivial,nofun⟩
    intro hit
    obtain ⟨_,_,e⟩ := List.mem_map.mp hit
    cases e
  rintro left preserve ⟨j,w⟩
  apply finish
  apply uniqueRounds _ nonces ok
  intro k n eq _
  apply preserve
  · apply keep
    · refine ⟨trivial,?_⟩
      rintro rfl
      cases eq
    · intro hit
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
      cases eq
  · intro hit
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
    cases eq

theorem uniqueTerminal (u : TableAt Third.schedule) (tree : Tree Third.schedule.logN)
    (r : Stage Third.schedule) :
    unique (fun _ => True) (terminal u tree r ids).run := by
  unfold terminal
  apply guarded
  apply trials (O := EndOracle) (fun i => .inl (r.exit,(Terminal.split r.column).2,i))
    (m := 2^queryBits) (fun _ => Equiv.refl (Link.Reservation Third.schedule.Position
      Third.schedule.queries)) ids
  · exact distinct.map (by intro i j e; cases e; rfl)
  · exact fun _ _ => trivial
  · rintro _ _ ⟨_,_,_⟩
    trivial

end Review.Sender
