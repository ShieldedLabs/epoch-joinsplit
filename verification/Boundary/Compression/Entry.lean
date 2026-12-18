import Boundary.Compression.FieldStream
import Boundary.Compression.Header
import Ironwood.Online.Log

noncomputable section
namespace Ironwood.Boundary.Entry
open Drift Ironwood.Security Ironwood.Verifier.Query Ironwood.Inner

open FieldStream
open scoped Classical BigOperators
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

abbrev Pins := Outer.Pins GF128 Outer.First.shape
abbrev High := Inner.High GF128 10 4

def split (a b : ℕ) : (Fin (a+b) → GF128) ≃ (Fin a → GF128) × (Fin b → GF128) where
  toFun z := (fun i => z (Fin.castAdd b i), fun i => z (Fin.natAdd a i))
  invFun p := Fin.append p.1 p.2
  left_inv _ := Fin.append_castAdd_natAdd
  right_inv p := by simp

def pins : (Fin 40 → GF128) ≃ Pins :=
  (Equiv.arrowCongr (finProdFinEquiv (m := 2) (n := 20)).symm (Equiv.refl _)).trans <|
    (Equiv.curry _ _ _).trans (Equiv.arrowCongr (Equiv.refl _) (split 4 16))

def entrySplit : Batch 10 ≃ Digest × Pins × (Fin 4 → Limb) :=
  (plain 10).trans <| Equiv.prodCongr (Equiv.refl _) <|
    (splitFields 40 4).trans <| Equiv.prodCongr pins (Equiv.refl _)

/-- The 10 packet coordinates precede the 4 high coordinates on the wire. -/
def high : (Fin 14 → GF128) ≃ High :=
  (split 10 4).trans (Equiv.prodComm _ _)

def tagSplit : Limb ≃ Fin 32 × Fin (2^59) :=
  (finCongr (by decide : 2^64 = 32 * 2^59)).trans finProdFinEquiv.symm

def innerSplit : Batch 4 ≃ Digest × (Fin 32 × Fin (2^59)) × High × (Fin 7 → Limb) :=
  (tagged 4).trans <| Equiv.prodCongr (Equiv.refl _) <| Equiv.prodCongr tagSplit <|
    (splitFields 14 7).trans <| Equiv.prodCongr high (Equiv.refl _)

def request (label : Inner.Attempts.Label) : Composition.Request :=
  (.prior (.later (.inr (.inl ()))),label)

def trial (r : Batch 4) (label : Inner.Attempts.Label) : Composition.Trial (request label) :=
  ((innerSplit r).2.1.1,.inl (innerSplit r).2.2.1)

theorem tag_ok (a : Answer) : (tagSplit (eight a 7)).1 = 0 ↔ (eight a 7).val < 2^59 := by
  rw [Fin.ext_iff]
  change (eight a 7).val / 2^59 = 0 ↔ _
  simp [Nat.div_eq_zero_iff]

theorem decode (r : Batch 4) (label : Inner.Attempts.Label) :
    Inner.Attempts.decode (trial r label) =
      if (eight (r 0) 7).val < 2^59 then some (innerSplit r).2.2.1 else none := by
  change (if (tagSplit (eight (r 0) 7)).1.val = 0 then some _ else none) = _
  have ht := tag_ok (r 0)
  rw [Fin.ext_iff] at ht
  simp only [← ht,Fin.val_zero]
  rfl

theorem pins_uniform : Uniform (fun r : Batch 10 => ((r 0).1,(entrySplit r).2.1)) := by
  let e := entrySplit.trans (Equiv.prodAssoc _ _ _).symm
  have h := Uniform.fst.comp (Uniform.equiv e)
  exact h

def taggedSplit : Batch 4 ≃ (Digest × Fin 32 × High) × Fin (2^59) × (Fin 7 → Limb) :=
  innerSplit.trans {
    toFun := fun (d,(t,u),x,v) => ((d,t,x),u,v)
    invFun := fun ((d,t,x),u,v) => (d,(t,u),x,v)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem tagged_uniform :
    Uniform (fun r : Batch 4 => ((r 0).1,(tagSplit (eight (r 0) 7)).1,(innerSplit r).2.2.1)) := by
  have h := Uniform.fst.comp (Uniform.equiv taggedSplit)
  exact h

abbrev Result := Option (Digest × Pins × High)
variable (nonce : BitVec 64)

/-- The initial nonce is decoded from two bytes. Keep the wider
channel check so callers outside the wire parser cannot skip it. -/
def innerGame (p : Pins) (s : Channel.State) : Game Result :=
  if nonce.toNat ≥ 2^64-1 then .done none else
  let b := Channel.block s 5 nonce
  .ask (key b 0) fun a =>
    if (eight a 7).val < 2^59 then
      read b 1 4 fun tail => .done (some (a.1,p,(innerSplit (Fin.cons a tail)).2.2.1))
    else .done none

def firstGame (ys : Channel.Bytes) (s : Channel.State) : Game Result :=
  read (Channel.block s 0 0) 0 11 fun r =>
    Channel.receive (innerGame nonce (entrySplit r).2.1) (Channel.empty (r 0).1) ys

def game (domain : Digest) (xs ys : Channel.Bytes) :=
  Channel.receive (firstGame nonce ys) (Channel.empty domain) xs

theorem within (domain : Digest) (xs ys : Channel.Bytes)
    (hx : xs.length = 240) (hy : ys.length = 32) :
    (game nonce domain xs ys).within 19 := by
  have last (p : Pins) (s : Channel.State) : (innerGame nonce p s).within 5 := by
    unfold innerGame
    split
    · trivial
    rw [Game.within]
    intro a
    split
    · exact read_cost _ _ _ _ (q := 0) (by intro; trivial)
    · trivial
  have first (s : Channel.State) : (firstGame nonce ys s).within 16 := by
    apply read_cost (q := 5)
    intro r
    exact Channel.receive_within (q := 0) (last _) _ _ (by simp [Channel.empty])
      (by simp [Channel.empty,hy])
  exact Channel.receive_within (q := 3) first _ _ (by simp [Channel.empty])
    (by simp [Channel.empty,hx])

variable (f : Channel.Table)

def result (p : Pins) (s : Channel.State) : List Key × Result :=
  let b := Channel.block s 5 nonce
  let r := stream f b 4
  if nonce.toNat ≥ 2^64-1 then (s.calls,none)
  else if (eight (r 0) 7).val < 2^59 then
    (s.calls ++ Channel.squeezeKeys b (List.range 5),some ((r 0).1,p,(innerSplit r).2.2.1))
  else (s.calls ++ [key b 0],none)

theorem inner_eq (p : Pins) (s : Channel.State) {l : Log Raw.O} (ok : Sampling.Consistent f l) :
    Drift.Table.play f (Raw.program (innerGame nonce p s)) (Channel.log f l s.calls) =
      (Channel.log f l (result nonce f p s).1,(result nonce f p s).2) := by
  by_cases bad : nonce.toNat ≥ 2^64-1
  · simp only [innerGame,result,bad,ite_true]; rfl
  let b := Channel.block s 5 nonce
  simp only [innerGame,result,bad,ite_false]
  rw [Sampling.ask f _ _ _ (Channel.consistent f ok _)]
  change Drift.Table.play f (Raw.program (if (eight (f (key b 0)) 7).val < 2^59 then _ else _)) _ = _
  by_cases tag : (eight (f (key b 0)) 7).val < 2^59
  · have ht : (eight (stream f b 4 0) 7).val < 2^59 := tag
    rw [ite_eq_left tag,read_eq f _ _ _ _ (Sampling.kept f (Channel.consistent f ok _) _)]
    have e : Fin.cons (f (key b 0)) (fun j : Fin 4 => f (key b (1+j.val))) = stream f b 4 := by
      funext i; fin_cases i <;> rfl
    rw [e]
    dsimp only [b] at ht
    simp only [ht,ite_true,Channel.log,List.foldl_append]
    rfl
  · have ht : ¬ (eight (stream f b 4 0) 7).val < 2^59 := tag
    rw [ite_eq_right tag]
    dsimp only [b] at ht
    simp only [ht,ite_false,Channel.log,List.foldl_append]
    rfl

def run (domain : Digest) (xs ys : Channel.Bytes) :=
  let s := Channel.absorb f (Channel.empty domain) xs
  let b := Channel.block s 0 0
  let r := stream f b 10
  let calls := s.calls ++ Channel.squeezeKeys b (List.range 11)
  let t := Channel.absorb f (Channel.empty (r 0).1) ys
  let z := result nonce f (entrySplit r).2.1 t
  (calls ++ z.1,z.2)

theorem play (domain : Digest) (xs ys : Channel.Bytes) {l : Log Raw.O}
    (ok : Sampling.Consistent f l) :
    Drift.Table.play f (Raw.program (game nonce domain xs ys)) l =
      (Channel.log f l (run nonce f domain xs ys).1,(run nonce f domain xs ys).2) := by
  let s := Channel.absorb f (Channel.empty domain) xs
  let b := Channel.block s 0 0
  let r := stream f b 10
  let pre := Channel.log f l (s.calls ++ Channel.squeezeKeys b (List.range 11))
  change Drift.Table.play f _ (Channel.log f l (Channel.empty domain).calls) = _
  rw [game,Channel.receive_eq f _ _ _ ok,firstGame,read_eq f _ _ _ _ (Channel.consistent f ok _),
    trace_eq]
  have hr : (fun j : Fin 11 => f (key b (0+j.val))) = r := by simp [r]; rfl
  have hl : Channel.log f (Channel.log f l s.calls) (Channel.squeezeKeys b (List.range' 0 11)) =
      pre := by simp only [pre,Channel.log,List.foldl_append,List.range_eq_range']
  rw [hr,hl]
  have c : Sampling.Consistent f pre := Channel.consistent f ok _
  have h := Channel.receive_eq f (innerGame nonce (entrySplit r).2.1)
    (Channel.empty (r 0).1) ys c
  rw [show Channel.log f pre (Channel.empty (r 0).1).calls = pre from rfl] at h
  rw [h,inner_eq _ _ _ _ c]
  simp only [run,Channel.log,List.foldl_append,pre]
  rfl

structure Input where
  domain : Digest
  publicRoot : Channel.Bytes
  answers : Channel.Bytes
  nonce : BitVec 64

def program (a : Game Input) := (Raw.program a).bind fun x =>
  Raw.program (game x.nonce x.domain x.publicRoot x.answers)

theorem adaptive (a : Game Input) {l : Log Raw.O} (ok : Sampling.Consistent f l) :
    let z := Drift.Table.play f (Raw.program a) l
    let x := z.2
    let out := run x.nonce f x.domain x.publicRoot x.answers
    Drift.Table.play f (program a) l = (Channel.log f z.1 out.1,out.2) := by
  induction a generalizing l with
  | done x => exact play _ _ _ _ _ ok
  | ask q next ih =>
    dsimp only
    rw [Sampling.ask f _ _ _ ok,program,Raw.program,Algo.bind,Drift.Table.play]
    cases e : l.lookup q with
    | some x =>
      rw [ok q x e,Sampling.record,ite_eq_right (by simp [e])]
      exact ih _ ok
    | none =>
      have fresh := Sampling.kept f ok q
      rw [Sampling.record,ite_eq_left e] at fresh ⊢
      exact ih _ fresh

end Ironwood.Boundary.Entry
