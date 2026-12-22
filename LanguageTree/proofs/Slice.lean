import Observation
/- The four slices are indexed from the least significant nibble.
   lo, b, c and hi are its bits in increasing order. a and d
   give the two transverse parities. -/
namespace Nib
open Observation
def lo (w i : Nat) := w.testBit (4*i)
def hi (w i : Nat) := w.testBit (4*i+3)
def b (w i : Nat) := w.testBit (4*i+1)
def c (w i : Nat) := w.testBit (4*i+2)
def a (w i : Nat) := xor (b w i) (c w i)
def d (w i : Nat) := xor (lo w i) (hi w i)
def Same (w v i : Nat) := lo w i = lo v i ∧ hi w i = hi v i ∧ a w i = a v i

theorem xcancel (x y z : Bool) : xor (xor x z) (xor y z) = xor x y := by
  cases x <;> cases y <;> cases z <;> decide

theorem xpair (x y u v : Bool) : xor (xor x y) (xor u v) = xor (xor x u) (xor y v) := by
  cases x <;> cases y <;> cases u <;> cases v <;> decide

theorem lo0 (w : Nat) : lo (step w) 0 = xor (lo w 1) (a w 0) := by
  simp only [lo,hi,step,a,d,b,c,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  change (xor (xor (xor (xor (xor (w.testBit 4) false) (w.testBit 2 && true)) false) (w.testBit 1 && true)) false) = _
  simp only [Bool.and_true,Bool.and_false,Bool.xor_false,Bool.xor_assoc]
  rw [Bool.xor_comm (w.testBit 2)]

theorem hi0 (w : Nat) : hi (step w) 0 = xor (hi w 1) (a w 0) := by
  simp only [lo,hi,step,a,d,b,c,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  change (xor (xor (xor (xor (xor (w.testBit 7) false) (w.testBit 5 && false)) (w.testBit 1 && true)) (w.testBit 4 && false)) (w.testBit 2 && true)) = _
  simp only [Bool.and_true,Bool.and_false,Bool.xor_false,Bool.xor_assoc]

theorem b0 (w : Nat) : b (step w) 0 = xor (b w 1) (d w 0) := by
  simp only [lo,hi,step,a,d,b,c,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  change (xor (xor (xor (xor (xor (w.testBit 5) false) (w.testBit 3 && true)) false) (w.testBit 2 && false)) (w.testBit 0 && true)) = _
  simp only [Bool.and_true,Bool.and_false,Bool.xor_false,Bool.xor_assoc]
  rw [Bool.xor_comm (w.testBit 3)]

theorem c0 (w : Nat) : c (step w) 0 = xor (c w 1) (d w 0) := by
  simp only [lo,hi,step,a,d,b,c,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  change (xor (xor (xor (xor (xor (w.testBit 6) false) (w.testBit 4 && false)) (w.testBit 0 && true)) (w.testBit 3 && true)) (w.testBit 1 && false)) = _
  simp only [Bool.and_true,Bool.and_false,Bool.xor_false,Bool.xor_assoc]

theorem a0 (w : Nat) : a (step w) 0 = a w 1 := by
  unfold a
  rw [b0,c0,xcancel]

theorem lo1 (w : Nat) : lo (step w) 1 = xor (xor (lo w 2) (lo w 0)) (a w 1) := by
  simp only [lo,hi,step,a,d,b,c,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  change (xor (xor (xor (xor (xor (w.testBit 8) (w.testBit 0 && true)) (w.testBit 6 && true)) (w.testBit 2 && false)) (w.testBit 5 && true)) (w.testBit 3 && false)) = _
  simp only [Bool.and_true,Bool.and_false,Bool.xor_false,Bool.xor_assoc]
  rw [Bool.xor_comm (w.testBit 6)]

theorem hi1 (w : Nat) : hi (step w) 1 = xor (xor (hi w 2) (hi w 0)) (a w 1) := by
  simp only [lo,hi,step,a,d,b,c,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  change (xor (xor (xor (xor (xor (w.testBit 11) (w.testBit 3 && true)) (w.testBit 9 && false)) (w.testBit 5 && true)) (w.testBit 8 && false)) (w.testBit 6 && true)) = _
  simp only [Bool.and_true,Bool.and_false,Bool.xor_false,Bool.xor_assoc]

theorem b1 (w : Nat) : b (step w) 1 = xor (xor (b w 2) (b w 0)) (d w 1) := by
  simp only [lo,hi,step,a,d,b,c,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  change (xor (xor (xor (xor (xor (w.testBit 9) (w.testBit 1 && true)) (w.testBit 7 && true)) (w.testBit 3 && false)) (w.testBit 6 && false)) (w.testBit 4 && true)) = _
  simp only [Bool.and_true,Bool.and_false,Bool.xor_false,Bool.xor_assoc]
  rw [Bool.xor_comm (w.testBit 7)]

theorem c1 (w : Nat) : c (step w) 1 = xor (xor (c w 2) (c w 0)) (d w 1) := by
  simp only [lo,hi,step,a,d,b,c,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  change (xor (xor (xor (xor (xor (w.testBit 10) (w.testBit 2 && true)) (w.testBit 8 && false)) (w.testBit 4 && true)) (w.testBit 7 && true)) (w.testBit 5 && false)) = _
  simp only [Bool.and_true,Bool.and_false,Bool.xor_false,Bool.xor_assoc]

theorem a1 (w : Nat) : a (step w) 1 = xor (a w 2) (a w 0) := by
  unfold a
  rw [b1,c1,xcancel,xpair]

theorem lo2 (w : Nat) : lo (step w) 2 = xor (xor (lo w 3) (lo w 1)) (a w 2) := by
  simp only [lo,hi,step,a,d,b,c,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  change (xor (xor (xor (xor (xor (w.testBit 12) (w.testBit 4 && true)) (w.testBit 10 && true)) (w.testBit 6 && false)) (w.testBit 9 && true)) (w.testBit 7 && false)) = _
  simp only [Bool.and_true,Bool.and_false,Bool.xor_false,Bool.xor_assoc]
  rw [Bool.xor_comm (w.testBit 10)]

theorem hi2 (w : Nat) : hi (step w) 2 = xor (xor (hi w 3) (hi w 1)) (a w 2) := by
  simp only [lo,hi,step,a,d,b,c,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  change (xor (xor (xor (xor (xor (w.testBit 15) (w.testBit 7 && true)) (w.testBit 13 && false)) (w.testBit 9 && true)) (w.testBit 12 && false)) (w.testBit 10 && true)) = _
  simp only [Bool.and_true,Bool.and_false,Bool.xor_false,Bool.xor_assoc]

theorem b2 (w : Nat) : b (step w) 2 = xor (xor (b w 3) (b w 1)) (d w 2) := by
  simp only [lo,hi,step,a,d,b,c,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  change (xor (xor (xor (xor (xor (w.testBit 13) (w.testBit 5 && true)) (w.testBit 11 && true)) (w.testBit 7 && false)) (w.testBit 10 && false)) (w.testBit 8 && true)) = _
  simp only [Bool.and_true,Bool.and_false,Bool.xor_false,Bool.xor_assoc]
  rw [Bool.xor_comm (w.testBit 11)]

theorem c2 (w : Nat) : c (step w) 2 = xor (xor (c w 3) (c w 1)) (d w 2) := by
  simp only [lo,hi,step,a,d,b,c,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  change (xor (xor (xor (xor (xor (w.testBit 14) (w.testBit 6 && true)) (w.testBit 12 && false)) (w.testBit 8 && true)) (w.testBit 11 && true)) (w.testBit 9 && false)) = _
  simp only [Bool.and_true,Bool.and_false,Bool.xor_false,Bool.xor_assoc]

theorem a2 (w : Nat) : a (step w) 2 = xor (a w 3) (a w 1) := by
  unfold a
  rw [b2,c2,xcancel,xpair]

theorem first {w v : Nat} (h : Same w v 0) (k : Same (step w) (step v) 0) : Same w v 1 := by
  rcases k with ⟨x,y,z⟩
  rw [lo0,lo0,h.2.2,Bool.xor_right_inj] at x
  rw [hi0,hi0,h.2.2,Bool.xor_right_inj] at y
  rw [a0,a0] at z
  exact ⟨x,y,z⟩

theorem second {w v : Nat} (h : Same w v 0) (j : Same w v 1)
    (k : Same (step w) (step v) 1) : Same w v 2 := by
  rcases k with ⟨x,y,z⟩
  rw [lo1,lo1,j.2.2,h.1,Bool.xor_right_inj,Bool.xor_right_inj] at x
  rw [hi1,hi1,j.2.2,h.2.1,Bool.xor_right_inj,Bool.xor_right_inj] at y
  rw [a1,a1,h.2.2,Bool.xor_right_inj] at z
  exact ⟨x,y,z⟩

theorem third {w v : Nat} (h : Same w v 1) (j : Same w v 2)
    (k : Same (step w) (step v) 2) : Same w v 3 := by
  rcases k with ⟨x,y,z⟩
  rw [lo2,lo2,j.2.2,h.1,Bool.xor_right_inj,Bool.xor_right_inj] at x
  rw [hi2,hi2,j.2.2,h.2.1,Bool.xor_right_inj,Bool.xor_right_inj] at y
  rw [a2,a2,h.2.2,Bool.xor_right_inj] at z
  exact ⟨x,y,z⟩
end Nib
