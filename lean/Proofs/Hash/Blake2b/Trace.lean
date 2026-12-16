import Proofs.Hash.Blake2b.Mix

/-! Connect all 96 G invocations to the independent BLAKE2b round function. -/
namespace Ironwood.R1CS.Circuit.RecoveryBlake2
open RecoveryJoinSplit.Blake2b PackedAdder

def input (i : Nat) : PinWord := consecutive (1+64*i)

structure Operation where
  mixIndex : Nat
  leftMessage : Nat
  rightMessage : Nat

def operation (r j : Nat) : Operation :=
  let s := permutations[r % 10]!
  ⟨j,s[2*j]!,s[2*j+1]!⟩

def schedule := (List.range 12).flatMap fun r => (List.range 8).map (operation r)

def select {α : Type} [Inhabited α] (st : Array α) (j : Nat) : Four α :=
  let a := j%4
  let d := j/4
  ⟨st[a]!,st[4+(a+d)%4]!,st[8+(a+2*d)%4]!,st[12+(a+3*d)%4]!⟩

def put {α : Type} [Inhabited α] (st : Array α) (j : Nat) (q : Four α) : Array α :=
  let a := j%4
  let d := j/4
  st.set! a q.a |>.set! (4+(a+d)%4) q.b |>.set! (8+(a+2*d)%4) q.c |>.set! (12+(a+3*d)%4) q.d

def wordG (m : Nat → Word) (st : Array Word) (op : Operation) : Array Word :=
  let a := op.mixIndex%4
  let d := op.mixIndex/4
  mix st a (4+(a+d)%4) (8+(a+2*d)%4) (12+(a+3*d)%4) (m op.leftMessage) (m op.rightMessage)

def words (w : Nat → Bool) (st : Array PinWord) := st.map (word w)

theorem readSelect (w : Nat → Bool) (st : Array PinWord) (j : Nat) (hs : st.size = 16) :
    readFour w (select st j) = select (words w st) j := by
  have get (i : Nat) (hi : i < 16) : (words w st)[i]! = word w st[i]! := by
    simp [words,getElem!_pos,hs,hi]
  simp only [select,readFour,get _ (show j%4 < 16 by omega),get _ (show 4+(j%4+j/4)%4 < 16 by omega),
    get _ (show 8+(j%4+2*(j/4))%4 < 16 by omega),get _ (show 12+(j%4+3*(j/4))%4 < 16 by omega)]

theorem readPut (w : Nat → Bool) (st : Array PinWord) (j : Nat) (q : Four PinWord) :
    words w (put st j q) = put (words w st) j (readFour w q) := by
  simp only [words,put,readFour,Array.set!_eq_setIfInBounds,Array.map_setIfInBounds]

def next (st : Array PinWord) (op : Operation) (e : Nat) : Array PinWord :=
  let p := 1665+e
  let old := select st op.mixIndex
  let mid := halfPins old p 32 24
  put st op.mixIndex (halfPins mid (p+192) 16 63)

def checkG (body : ChipBody) (st : Array PinWord) (op : Operation) (e : Nat) : Bool :=
  let p := 1665+e
  let old := select st op.mixIndex
  checkHalf body e p 32 24 old (input (8+op.leftMessage)) &&
    checkHalf body (e+192) (p+192) 16 63 (halfPins old p 32 24) (input (8+op.rightMessage))

theorem nextSize (st : Array PinWord) (op : Operation) (e : Nat) : (next st op e).size = st.size := by
  simp [next,put,Array.set!_eq_setIfInBounds]

theorem g_sound {w : Nat → Bool} {body : ChipBody} (sat : body.LocalHolds w) (unit : w 0 = true)
    {st : Array PinWord} {op : Operation} {e : Nat} (size : st.size = 16) (h : checkG body st op e) :
    words w (next st op e) = wordG (fun i => word w (input (8+i))) (words w st) op := by
  obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp h
  simp only [next,readPut,half_sound sat unit (by decide) (by decide) two,
    half_sound sat unit (by decide) (by decide) one,readSelect _ _ _ size]
  rfl

def replay (body : ChipBody) : List Operation → Array PinWord → Nat → Array PinWord × Bool
  | [], st, _ => (st,true)
  | op :: ops, st, e =>
    let tail := replay body ops (next st op e) (e+384)
    (tail.1,checkG body st op e && tail.2)

/-- Every satisfying trace which passes the matrix checker performs the
entire RFC word schedule, for arbitrary chaining value and message inputs. -/
theorem replay_sound {w : Nat → Bool} {body : ChipBody} (sat : body.LocalHolds w) (unit : w 0 = true)
    (ops : List Operation) (st : Array PinWord) (e : Nat) (size : st.size = 16)
    (h : (replay body ops st e).2) :
    words w (replay body ops st e).1 = ops.foldl (wordG (fun i => word w (input (8+i)))) (words w st) := by
  induction ops generalizing st e with
  | nil => rfl
  | cons op ops ih =>
    obtain ⟨localOK,tailOK⟩ := Bool.and_eq_true_iff.mp h
    simpa only [replay,List.foldl_cons,g_sound sat unit size localOK] using
      ih (next st op e) (e+384) ((nextSize ..).trans size) tailOK

end Ironwood.R1CS.Circuit.RecoveryBlake2
