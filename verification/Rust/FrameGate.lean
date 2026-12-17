import Rust.InnerFrame

/-! The RSM3 fixed gate and parser fail on exactly the same byte strings
for the packed Recovery public input. -/
noncomputable section
namespace Ironwood.Verifier.Rust.EntryCodec
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit epoch_joinsplit.codec Ironwood.Boundary
set_option maxHeartbeats 1050000
set_option maxRecDepth 5400

def Fits (xs : List U8) : Prop :=
  2004 ≤ xs.length ∧ xs.length ≤ 83564 ∧ xs.length % 32 = 83564 % 32

theorem valid_size {xs : List U8} {a : Recovery.Frame} {ws : List UInt64}
    (pass : Recovery.parse ws (proof xs) = some a) : Fits xs := by
  have enough := (parsed pass).fits
  simp only [Recovery.parse,_root_.Bind.bind,Option.bind_eq_some_iff] at pass
  obtain ⟨_,_,_,len,_⟩ := pass
  simp only [guard,size] at len
  split at len <;> [exact ⟨enough,by assumption⟩; contradiction]

theorem magic_back (xs : List U8) (good : xs.take 4 = magic) :
    (proof xs).extract 0 4 = "RSM3".toUTF8 := by
  have data : ((proof xs).extract 0 4).data.toList = "RSM3".toUTF8.data.toList := by
    simp only [ByteArray.data_extract,proof,Array.toList_extract,
      List.extract,List.drop_zero,Nat.sub_zero,← List.map_take,good]
    unfold magic composition.recovery.MAGIC
    rfl
  exact ByteArray.ext (Array.toList_inj.mp data)

theorem success (x : Security.Public) {xs : List U8}
    (sizeOK : Fits xs) (tag : xs.take 4 = magic) :
    ∃ f, Recovery.parse (Entry.words x) (proof xs) = some f := by
  have first : (Entry.words x).length = 26 ∧
      ((Entry.words x).head?.getD 0 &&& 1) = 1 := by
    constructor
    · simp [Entry.words]
    · simp only [Entry.words,List.ofFn_succ,List.head?_cons,Option.getD_some]
      rw [show R1CS.Circuit.JoinSplit.Public.pack x 0 = 1 from by simp [R1CS.Circuit.JoinSplit.Public.pack]]
      decide
  have len : (proof xs).size ≤ 83564 ∧ (proof xs).size % 32 = 83564 % 32 := by
    simpa only [size] using sizeOK.2
  have fit : Recovery.tailStart ≤ (proof xs).size := by
    rw [size]; exact sizeOK.1
  simp only [Recovery.parse,guard,first,len,magic_back xs tag,beq_self_eq_true,
    ite_true,dite_eq_left fit,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  exact ⟨_,rfl⟩

end Ironwood.Verifier.Rust.EntryCodec
