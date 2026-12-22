import Observation

/- A slice with equal middle bits is already determined at the chosen
   position once the middle-bit parity and the S00 symbol are known. -/
namespace Digits
open Observation

theorem stepBound (w : Nat) (hw : w < 65536) : step w < 65536 := by
  unfold step
  change _ < 2^16
  have a : w &&& 4095 ≤ 4095 := Nat.and_le_right
  have b : w &&& 13107 ≤ 13107 := Nat.and_le_right
  have c : w &&& 21845 ≤ 21845 := Nat.and_le_right
  have d : w &&& 52428 ≤ 52428 := Nat.and_le_right
  have e : w &&& 43690 ≤ 43690 := Nat.and_le_right
  repeat' apply Nat.xor_lt_two_pow
  all_goals simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  all_goals omega

theorem digitBound (x : Nat) (hx : x < 16) : digit x < 16 :=
  (sliceFacts x hx).1

def slice (w i : Nat) := (w >>> (4*i)) % 16

theorem bit (w i j : Nat) (hj : j < 4) :
    (slice w i).testBit j = w.testBit (4*i+j) := by
  change ((w >>> (4*i)) % 2^4).testBit j = _
  rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.testBit_shiftRight]

theorem same (w v i : Nat) (hw : w < 65536) (hv : v < 65536)
    (hi : i < 4) (hs : s00 w = s00 v) : digit (slice w i) = digit (slice v i) := by
  have w0 := digitBound (w % 16) (by omega)
  have w1 := digitBound (w / 16 % 16) (by omega)
  have w2 := digitBound (w / 256 % 16) (by omega)
  have v0 := digitBound (v % 16) (by omega)
  have v1 := digitBound (v / 16 % 16) (by omega)
  have v2 := digitBound (v / 256 % 16) (by omega)
  unfold s00 at hs
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · change digit (w % 16) = digit (v % 16)
    omega
  · simp only [slice, Nat.shiftRight_eq_div_pow]
    change digit (w / 16 % 16) = digit (v / 16 % 16)
    omega
  · simp only [slice, Nat.shiftRight_eq_div_pow]
    change digit (w / 256 % 16) = digit (v / 256 % 16)
    omega
  · simp only [slice, Nat.shiftRight_eq_div_pow]
    change digit (w / 4096 % 16) = digit (v / 4096 % 16)
    rw [Nat.mod_eq_of_lt (by omega : w / 4096 < 16), Nat.mod_eq_of_lt (by omega : v / 4096 < 16)]
    omega

set_option maxHeartbeats 1000000 in
theorem disarmXor (w v i : Nat) (hw : w < 65536) (hv : v < 65536)
    (hi : i < 4) (hs : s00 w = s00 v)
    (hx : xor (w.testBit (4*i+1)) (w.testBit (4*i+2)) =
          xor (v.testBit (4*i+1)) (v.testBit (4*i+2)))
    (ha : xor (w.testBit (4*i+1)) (w.testBit (4*i+2)) = false) :
    w.testBit (4*i+1) = v.testBit (4*i+1) := by
  have chk : ∀ a b : Fin 16, digit a.val = digit b.val →
      xor (a.val.testBit 1) (a.val.testBit 2) = xor (b.val.testBit 1) (b.val.testBit 2) →
      xor (a.val.testBit 1) (a.val.testBit 2) = false →
      a.val.testBit 1 = b.val.testBit 1 := by decide
  have h := chk ⟨slice w i,Nat.mod_lt _ (by decide)⟩ ⟨slice v i,Nat.mod_lt _ (by decide)⟩
            (same w v i hw hv hi hs)
  simp only [bit _ _ 1 (by decide),bit _ _ 2 (by decide)] at h
  exact h hx ha

theorem disarm (w v i : Nat) (hw : w < 65536) (hv : v < 65536)
    (hi : i < 4) (hs : s00 w = s00 v)
    (_h0 : w.testBit (4*i) = v.testBit (4*i))
    (_h3 : w.testBit (4*i+3) = v.testBit (4*i+3))
    (hx : xor (w.testBit (4*i+1)) (w.testBit (4*i+2)) =
          xor (v.testBit (4*i+1)) (v.testBit (4*i+2)))
    (ha : xor (w.testBit (4*i+1)) (w.testBit (4*i+2)) = false) :
    w.testBit (4*i+1) = v.testBit (4*i+1) :=
  disarmXor w v i hw hv hi hs hx ha
/-- Equal S00 symbols alone would not justify dropping the parity premise. -/
theorem missingParity : s00 8 = s00 2 ∧
    xor (Nat.testBit 8 1) (Nat.testBit 8 2) = false ∧
    Nat.testBit 8 1 ≠ Nat.testBit 2 1 := by decide

end Digits
