import Adaptive
namespace Ends
open Observation Nib

theorem outerLow (w : Nat) (hw : w < 65536) :
    lo (step w) 3 = xor (lo w 2) (a w 3) := by
  have h : w.testBit 16 = false := Nat.testBit_lt_two_pow hw
  simp only [lo,step,a,b,c,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  change xor (xor (xor (xor (xor (w.testBit 16) (w.testBit 8 && true))
    (w.testBit 14 && true)) (w.testBit 10 && false)) (w.testBit 13 && true)) (w.testBit 11 && false) = _
  simp only [h,Bool.and_true,Bool.and_false,Bool.xor_false,Bool.false_xor,Bool.xor_assoc]
  rw [Bool.xor_comm (w.testBit 14)]

theorem outerHigh (w : Nat) (hw : w < 65536) :
    hi (step w) 3 = xor (hi w 2) (a w 3) := by
  have h : w.testBit 19 = false := Nat.testBit_lt_two_pow (by omega)
  simp only [hi,step,a,b,c,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  change xor (xor (xor (xor (xor (w.testBit 19) (w.testBit 11 && true))
    (w.testBit 17 && false)) (w.testBit 13 && true)) (w.testBit 16 && false)) (w.testBit 14 && true) = _
  simp only [h,Bool.and_true,Bool.and_false,Bool.xor_false,Bool.false_xor,Bool.xor_assoc]

theorem cancel (p q : Bool) : xor (xor p q) q = p := by
  cases p <;> cases q <;> decide

theorem dropThird (p q r s : Bool) :
    xor (xor (xor p q) r) (xor q s) = xor (xor p r) s := by
  cases p <;> cases q <;> cases r <;> cases s <;> decide

theorem doubleLow (w : Nat) :
    lo (step (step w)) 0 = xor (lo w 2) (lo w 0) := by
  rw [lo0,lo1,a0,cancel]

theorem tripleLow (w : Nat) :
    lo (step (step (step w))) 0 = xor (xor (lo w 3) (a w 2)) (a w 0) := by
  rw [doubleLow,lo2,lo0,dropThird]

theorem lowBit (w v : Nat) (h : m09 w % 16 = m09 v % 16) : lo w 0 = lo v 0 := by
  have e := congrArg (fun x : Nat => x.testBit 0) h
  change (m09 w % 16).testBit 0 = (m09 v % 16).testBit 0 at e
  rw [Low.take _ _ (by decide),Low.take _ _ (by decide),Low.corner,Low.corner] at e
  exact e
end Ends
