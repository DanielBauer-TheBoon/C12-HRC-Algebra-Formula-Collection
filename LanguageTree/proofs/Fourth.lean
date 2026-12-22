import Ends

/- Four steps carry slice two of the initial word to slice zero.
   Thus the low nibble of M09 in phase four can be paired with an
   S00 symbol from phase zero. The same applies one step later. -/
namespace Fourth
open Observation Nib

theorem outerB (w : Nat) (hw : w < 65536) :
    b (step w) 3 = xor (b w 2) (d w 3) := by
  have h : w.testBit 17 = false := Nat.testBit_lt_two_pow (by omega)
  simp only [b,d,lo,hi,step,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  change xor (xor (xor (xor (xor (w.testBit 17) (w.testBit 9 && true))
    (w.testBit 15 && true)) (w.testBit 11 && false)) (w.testBit 14 && false)) (w.testBit 12 && true) = _
  simp only [h,Bool.and_true,Bool.and_false,Bool.xor_false,Bool.false_xor,Bool.xor_assoc]
  rw [Bool.xor_comm (w.testBit 15)]

theorem outerC (w : Nat) (hw : w < 65536) :
    c (step w) 3 = xor (c w 2) (d w 3) := by
  have h : w.testBit 18 = false := Nat.testBit_lt_two_pow (by omega)
  simp only [c,d,lo,hi,step,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  change xor (xor (xor (xor (xor (w.testBit 18) (w.testBit 10 && true))
    (w.testBit 16 && false)) (w.testBit 12 && true)) (w.testBit 15 && true)) (w.testBit 13 && false) = _
  simp only [h,Bool.and_true,Bool.and_false,Bool.xor_false,Bool.false_xor,Bool.xor_assoc]

theorem d0 (w : Nat) : d (step w) 0 = d w 1 := by
  unfold d
  rw [lo0,hi0,xcancel]

theorem d2 (w : Nat) : d (step w) 2 = xor (d w 3) (d w 1) := by
  unfold d
  rw [lo2,hi2,xcancel,xpair]

theorem scalar (x p : Nat → Nat → Bool)
    (x0 : ∀ u, x (step u) 0 = xor (x u 1) (p u 0))
    (x1 : ∀ u, x (step u) 1 = xor (xor (x u 2) (x u 0)) (p u 1))
    (x2 : ∀ u, x (step u) 2 = xor (xor (x u 3) (x u 1)) (p u 2))
    (x3 : ∀ u, u < 65536 → x (step u) 3 = xor (x u 2) (p u 3))
    (p0 : ∀ u, p (step u) 0 = p u 1)
    (p2 : ∀ u, p (step u) 2 = xor (p u 3) (p u 1))
    (w : Nat) (hw : w < 65536) : x (state w 4) 0 = x w 2 := by
  have left (u : Nat) : x (step (step u)) 0 = xor (x u 2) (x u 0) := by
    rw [x0,x1,p0,Ends.cancel]
  have middle : x (step (step w)) 2 = x w 0 := by
    rw [x2,x3 _ hw,x1,p2,← xpair,Ends.cancel,Ends.cancel]
    cases x w 2 <;> cases x w 0 <;> decide
  change x (step (step (step (step w)))) 0 = x w 2
  rw [left,middle,left]
  cases x w 2 <;> cases x w 0 <;> decide

theorem low (w : Nat) (hw : w < 65536) :
    state w 4 % 16 = Digits.slice w 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < 4
  · rw [Low.take _ _ h,Digits.bit _ _ _ h]
    have cases4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases4 with rfl | rfl | rfl | rfl
    · exact scalar lo a lo0 lo1 lo2 Ends.outerLow a0 a2 w hw
    · exact scalar b d b0 b1 b2 outerB d0 d2 w hw
    · exact scalar c d c0 c1 c2 outerC d0 d2 w hw
    · exact scalar hi a hi0 hi1 hi2 Ends.outerHigh a0 a2 w hw
  · change (state w 4 % 2^4).testBit i = ((w >>> 8) % 2^4).testBit i
    simp only [Nat.testBit_mod_two_pow,decide_eq_false h,Bool.false_and]

theorem transfer (w v : Nat) (hw : w < 65536) (hv : v < 65536)
    (s : s00 w = s00 v) (m : m09 (state w 4) % 16 = m09 (state v 4) % 16) :
    Same w v 2 := by
  have e : digit (state w 4 % 16) = digit (state v 4 % 16) := by
    rw [low _ hw,low _ hv]
    exact Digits.same w v 2 hw hv (by decide) s
  have rel := Low.base (state w 4) (state v 4) e m
  have t (u : Nat) (hu : u < 65536) (j : Nat) (hj : j < 4) :
      (state u 4).testBit j = u.testBit (4*2+j) := by
    rw [← Low.take _ _ hj,low _ hu,Digits.bit _ _ _ hj]
  simp only [t w hw 0 (by decide), t w hw 1 (by decide), t w hw 2 (by decide), t w hw 3 (by decide),
    t v hv 0 (by decide), t v hv 1 (by decide), t v hv 2 (by decide), t v hv 3 (by decide)] at rel
  exact rel
end Fourth
