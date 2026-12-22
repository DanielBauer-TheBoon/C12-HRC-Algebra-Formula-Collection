import Fourth

/- The sixth power of the open-block update is the identity on the
   16-bit space. This does not claim minimal period six for each word. -/
namespace Period
open Observation Nib

theorem a3 (w : Nat) (hw : w < 65536) : a (step w) 3 = a w 2 := by
  unfold a
  rw [Fourth.outerB _ hw,Fourth.outerC _ hw,xcancel]

theorem d1 (w : Nat) : d (step w) 1 = xor (d w 2) (d w 0) := by
  unfold d
  rw [lo1,hi1,xcancel,xpair]

theorem d3 (w : Nat) (hw : w < 65536) : d (step w) 3 = d w 2 := by
  unfold d
  rw [Ends.outerLow _ hw,Ends.outerHigh _ hw,xcancel]

/-- Every bit channel obeys the same two-step rule. The transverse
   parity cancels, leaving two independent pairs of slice positions. -/
theorem channel (x p : Nat → Nat → Bool)
    (x0 : ∀ u, x (step u) 0 = xor (x u 1) (p u 0))
    (x1 : ∀ u, x (step u) 1 = xor (xor (x u 2) (x u 0)) (p u 1))
    (x2 : ∀ u, x (step u) 2 = xor (xor (x u 3) (x u 1)) (p u 2))
    (x3 : ∀ u, u < 65536 → x (step u) 3 = xor (x u 2) (p u 3))
    (p0 : ∀ u, p (step u) 0 = p u 1)
    (p1 : ∀ u, p (step u) 1 = xor (p u 2) (p u 0))
    (p2 : ∀ u, p (step u) 2 = xor (p u 3) (p u 1))
    (p3 : ∀ u, u < 65536 → p (step u) 3 = p u 2)
    (w : Nat) (hw : w < 65536) (i : Nat) (hi' : i < 4) :
    x (state w 6) i = x w i := by
  have t0 (u : Nat) : x (step (step u)) 0 = xor (x u 2) (x u 0) := by
    rw [x0,x1,p0,Ends.cancel]
  have t1 (u : Nat) : x (step (step u)) 1 = x u 3 := by
    rw [x1,x2,x0,p1,← xpair,Ends.cancel,Ends.cancel,Ends.cancel]
  have t2 (u : Nat) (hu : u < 65536) : x (step (step u)) 2 = x u 0 := by
    rw [x2,x3 _ hu,x1,p2,← xpair,Ends.cancel,Ends.cancel]
    cases x u 2 <;> cases x u 0 <;> decide
  have t3 (u : Nat) (hu : u < 65536) : x (step (step u)) 3 = xor (x u 3) (x u 1) := by
    rw [x3 _ (Digits.stepBound _ hu),x2,p3 _ hu,Ends.cancel]
  have h2 := Digits.stepBound _ (Digits.stepBound _ hw)
  have h4 := Digits.stepBound _ (Digits.stepBound _ h2)
  change x (step (step (step (step (step (step w)))))) i = _
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · rw [t0,t2 _ h2,t0 (step (step w)),t2 _ hw,t0]
    cases x w 2 <;> cases x w 0 <;> decide
  · rw [t1,t3 _ h2,t3 _ hw,t1]
    cases x w 3 <;> cases x w 1 <;> decide
  · rw [t2 _ h4,t0,t2 _ hw,t0]
    cases x w 2 <;> cases x w 0 <;> decide
  · rw [t3 _ h4,t3 _ h2,t1 (step (step w)),t3 _ hw,t1]
    cases x w 3 <;> cases x w 1 <;> decide

theorem loop (w : Nat) (hw : w < 65536) : state w 6 = w := by
  have small : state w 6 < 65536 := by
    have all (n : Nat) : state w n < 65536 := by
      induction n with
      | zero => exact hw
      | succ _ ih => exact Digits.stepBound _ ih
    exact all 6
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 16
  · have eq : k = 4*(k/4) + k%4 := by omega
    rw [eq]
    have h : k/4 < 4 := by omega
    rcases (show k%4 = 0 ∨ k%4 = 1 ∨ k%4 = 2 ∨ k%4 = 3 by omega) with z | z | z | z
    · rw [z]
      exact channel lo a lo0 lo1 lo2 Ends.outerLow a0 a1 a2 a3 w hw _ h
    · rw [z]
      exact channel b d b0 b1 b2 Fourth.outerB Fourth.d0 d1 Fourth.d2 d3 w hw _ h
    · rw [z]
      exact channel c d c0 c1 c2 Fourth.outerC Fourth.d0 d1 Fourth.d2 d3 w hw _ h
    · rw [z]
      exact channel hi a hi0 hi1 hi2 Ends.outerHigh a0 a1 a2 a3 w hw _ h
  · have le : 65536 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 16 ≤ k)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small le),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw le)]

end Period
