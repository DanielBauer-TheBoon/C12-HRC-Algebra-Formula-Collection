import Slice
import Low
import Digits
import Prefix
import Closure

/- The decoder needs two full S00 symbols and six low nibbles.
   A tag uses exactly two bits in a different convention from an ordinal. -/
namespace Adaptive
open Nib Observation PhaseCheck

structure Data where
  s0 : Nat
  s1 : Nat
  s2 : Nat
  s3 : Nat
  m0 : Nat
  m1 : Nat
  m2 : Nat
  m3 : Nat
  deriving DecidableEq

def takeData (r : Reading) : Data :=
  ⟨r.1.getD 0 0, r.1.getD 1 0, r.1.getD 2 0 % 16, r.1.getD 3 0 % 16,
   r.2.getD 0 0 % 16, r.2.getD 1 0 % 16, r.2.getD 2 0 % 16, r.2.getD 3 0 % 16⟩

def measure (w : Nat) := takeData (profile w)

theorem early (w : Nat) : takeData (Prefix.prefix w 4) = measure w := by rfl

theorem lowDigit (w : Nat) : s00 w % 16 = digit (w % 16) := by
  have h := Digits.digitBound (w%16) (by omega)
  unfold s00
  omega

theorem start {w v : Nat} (h : s00 w % 16 = s00 v % 16)
    (j : m09 w % 16 = m09 v % 16) : Same w v 0 := by
  rw [lowDigit,lowDigit] at h
  exact Low.base w v h j

theorem extract {w v : Nat} (e : measure w = measure v) :
    Same w v 0 ∧ Same (step w) (step v) 0 ∧
    Same (step (step w)) (step (step v)) 0 ∧
    Same (step (step (step w))) (step (step (step v))) 0 := by
  exact ⟨start (congrArg (fun t => t.s0 % 16) e) (congrArg Data.m0 e),
         start (congrArg (fun t => t.s1 % 16) e) (congrArg Data.m1 e),
         start (congrArg Data.s2 e) (congrArg Data.m2 e),
         start (congrArg Data.s3 e) (congrArg Data.m3 e)⟩

theorem propagate {w v : Nat} (e : measure w = measure v) :
    Same w v 0 ∧ Same w v 1 ∧ Same w v 2 ∧ Same w v 3 := by
  obtain ⟨u0,u1,u2,u3⟩ := extract e
  have v0 := first u0 u1
  have v1 := first u1 u2
  have v2 := first u2 u3
  have z0 := second u0 v0 v1
  have z1 := second u1 v1 v2
  exact ⟨u0,v0,z0,third v0 z0 z1⟩

def pick (w i : Nat) := if a w i then b w i else b w (i+2)
def mark (w : Nat) : Fin 4 :=
  ⟨(pick w 0).toNat + 2*(pick w 1).toNat, by
    cases pick w 0 <;> cases pick w 1 <;> decide⟩

theorem unpackMark {w v : Nat} (h : mark w = mark v) :
    pick w 0 = pick v 0 ∧ pick w 1 = pick v 1 := by
  have chk : ∀ i j k l : Bool, i.toNat + 2*j.toNat = k.toNat + 2*l.toNat → i=k ∧ j=l := by decide
  exact chk _ _ _ _ (congrArg Fin.val h)

theorem between (w i : Nat) (hi : i < 2) :
    a (step w) (i+1) = xor (a w (i+2)) (a w i) ∧
    b (step w) (i+1) = xor (xor (b w (i+2)) (b w i)) (d w (i+1)) := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact ⟨a1 w,b1 w⟩
  · exact ⟨a2 w,b2 w⟩

/-- Each pair of alternate slices has a single unresolved choice.
    If both middle parities are true, the slice between them has
    false middle parity on the next step. Its S00 digit fixes the tie. -/
theorem pair {w v i : Nat} (hw : w < 65536) (hv : v < 65536) (hi : i < 2)
    (s : s00 w = s00 v) (t : s00 (step w) = s00 (step v))
    (l : Same w v i) (m : Same w v (i+1)) (r : Same w v (i+2))
    (p : pick w i = pick v i) : b w i = b v i ∧ b w (i+2) = b v (i+2) := by
  unfold pick at p
  rw [← l.2.2] at p
  cases h : a w i with
  | false =>
    simp only [h, Bool.false_eq_true, if_false] at p
    exact ⟨Digits.disarmXor w v i hw hv (by omega) s l.2.2 h,p⟩
  | true =>
    simp only [h, if_true] at p
    refine ⟨p,?_⟩
    cases k : a w (i+2) with
    | false => exact Digits.disarmXor w v (i+2) hw hv (by omega) s r.2.2 k
    | true =>
      obtain ⟨x,y⟩ := between w i hi
      obtain ⟨u,z⟩ := between v i hi
      have ex : a (step w) (i+1) = a (step v) (i+1) := by rw [x,u,l.2.2,r.2.2]
      have hx : a (step w) (i+1) = false := by rw [x,h,k]; rfl
      have mid : b (step w) (i+1) = b (step v) (i+1) :=
        Digits.disarmXor _ _ _ (Digits.stepBound w hw) (Digits.stepBound v hv) (by omega) t ex hx
      have hd : d w (i+1) = d v (i+1) := by unfold d; rw [m.1,m.2.1]
      rw [y,z,p,hd,Bool.xor_right_inj,Bool.xor_right_inj] at mid
      exact mid

theorem wholeSlice {w v i : Nat} (r : Same w v i) (s : b w i = b v i) :
    Digits.slice w i = Digits.slice v i := by
  have thirdBit := r.2.2
  unfold a at thirdBit
  rw [s,Bool.xor_left_inj] at thirdBit
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases small : j < 4
  · rw [Digits.bit _ _ _ small,Digits.bit _ _ _ small]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · exact r.1
    · exact s
    · exact thirdBit
    · exact r.2.1
  · have high : 2^4 ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    have z (x : Nat) : (Digits.slice x i).testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0 < 16)) high)
    rw [z,z]

theorem recover (w v : Nat) (hw : w < 65536) (hv : v < 65536)
    (s : s00 w = s00 v) (t : s00 (step w) = s00 (step v))
    (u0 : Same w v 0) (u1 : Same w v 1) (u2 : Same w v 2) (u3 : Same w v 3)
    (h : mark w = mark v) : w = v := by
  obtain ⟨p,q⟩ := unpackMark h
  obtain ⟨k0,k2⟩ := pair hw hv (by decide : 0 < 2) s t u0 u1 u2 p
  obtain ⟨k1,k3⟩ := pair hw hv (by decide : 1 < 2) s t u1 u2 u3 q
  have h0 := wholeSlice u0 k0
  have h1 := wholeSlice u1 k1
  have h2 := wholeSlice u2 k2
  have h3 := wholeSlice u3 k3
  simp only [Digits.slice,Nat.shiftRight_eq_div_pow] at h0 h1 h2 h3
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h0
  change w/16%16 = v/16%16 at h1
  change w/256%16 = v/256%16 at h2
  change w/4096%16 = v/4096%16 at h3
  omega

theorem injective (w v : Nat) (hw : w < 65536) (hv : v < 65536)
    (e : measure w = measure v) (h : mark w = mark v) : w = v := by
  obtain ⟨u0,u1,u2,u3⟩ := propagate e
  exact recover w v hw hv (congrArg Data.s0 e) (congrArg Data.s1 e) u0 u1 u2 u3 h

/-- Finite reference decoder. No choice axiom or native reduction.
    The Python implementation uses a faster direct slice inversion. -/
def decode (data : Data) (k : Fin 4) : Option Nat :=
  (List.range 65536).find? fun x => decide (measure x = data ∧ mark x = k)

theorem sound (data : Data) (k : Fin 4) (x : Nat) (h : decode data k = some x) :
    x < 65536 ∧ measure x = data ∧ mark x = k := by
  unfold decode at h
  have key := List.find?_some h
  have inside := List.mem_of_find?_eq_some h
  exact ⟨List.mem_range.mp inside,of_decide_eq_true key⟩

theorem back (w : Nat) (hw : w < 65536) : decode (measure w) (mark w) = some w := by
  cases h : decode (measure w) (mark w) with
  | none =>
    have bad := List.find?_eq_none.mp h w (List.mem_range.mpr hw)
    exact False.elim (bad (decide_eq_true ⟨rfl,rfl⟩))
  | some v =>
    obtain ⟨hv,he,hk⟩ := sound _ _ _ h
    exact congrArg some (injective _ _ hv hw he hk)

/-- Rechecking the original full record avoids accepting a spurious profile. -/
def read (r : Reading) (k : Fin 4) : Option Nat :=
  (decode (takeData r) k).bind fun w => if profile w = r then some w else none

theorem readBack (w : Nat) (hw : w < 65536) : read (profile w) (mark w) = some w := by
  change (decode (measure w) (mark w)).bind _ = _
  rw [back w hw]
  simp

theorem checkRecord (r : Reading) (k : Fin 4) (w : Nat) (h : read r k = some w) :
    w < 65536 ∧ profile w = r ∧ mark w = k := by
  unfold read at h
  cases e : decode (takeData r) k with
  | none => simp [e] at h
  | some v =>
    obtain ⟨hv,_,hk⟩ := sound _ _ _ e
    by_cases valid : profile v = r
    · simp [e,valid] at h
      subst w
      exact ⟨hv,valid,hk⟩
    · simp [e,valid] at h

def tags : List (Fin 4) := [0,1,2,3]
def rows (r : Reading) := tags.filterMap (read r)

theorem rowBound (r : Reading) : (rows r).length ≤ 4 :=
  List.length_filterMap_le (read r) tags

theorem rowExact (r : Reading) (w : Nat) :
    w ∈ rows r ↔ w < 65536 ∧ profile w = r := by
  constructor
  · intro h
    obtain ⟨k,_,e⟩ := List.mem_filterMap.mp h
    have answer := checkRecord r k w e
    exact ⟨answer.1,answer.2.1⟩
  · rintro ⟨hw,rfl⟩
    have allTags : ∀ k : Fin 4, k ∈ tags := by decide
    exact List.mem_filterMap.mpr ⟨mark w,allTags _,readBack w hw⟩

/-- This discharges the earlier external enumeration premise in Closure.widths. -/
theorem covered : Closure.Covered rows := by
  intro w hw
  exact ⟨(rowExact (profile w) w).mpr ⟨hw,rfl⟩,rowBound _⟩

theorem exactWidths :
    Closure.Exact Fibres.zero 2 ∧ Closure.Exact Fibres.evenShift 4 ∧
    Closure.Exact Fibres.free 5 := Closure.widths rows covered

theorem adaptiveAligned : Fibres.Works Fibres.zero 2 := by
  refine ⟨fun w _ => mark w,read,?_⟩
  intro w hw k hk
  have z : k = 0 := by simpa [Fibres.zero] using hk
  subst k
  simpa [shift] using readBack w hw

theorem firstFour : Prefix.Works 4 2 := by
  refine ⟨mark,fun r k => decode (takeData r) k,?_⟩
  intro w hw
  exact back w hw

theorem exactPrefix : Prefix.Works 4 2 ∧ ∀ n b, Prefix.Works n b → b ≤ 2 → 4 ≤ n :=
  ⟨firstFour,Prefix.minimum⟩

theorem fixtures :
    [0x03A3,0x03C3,0x05A5,0x05C5,0x033F,0x3F0C].map (fun w => (mark w).val) =
    [3,1,2,0,3,2] := by decide
end Adaptive
