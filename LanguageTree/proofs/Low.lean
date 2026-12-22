import Observation

/- A small low-nibble certificate. The masks in M09 leave bits zero and
   three of the output independent of all higher nibbles. These two bits
   together with the S00 symbol determine the stated three invariants. -/
namespace Low
open Observation

theorem corner (w : Nat) : (m09 w).testBit 0 = w.testBit 0 := by
  unfold m09
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft]
  simp [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft]

theorem far (w : Nat) : (m09 w).testBit 3 =
    (w.testBit 3 && !(w.testBit 1 || (w.testBit 2 || w.testBit 0))) := by
  unfold m09
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft]
  simp [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft]

theorem take (w i : Nat) (h : i < 4) :
    (w % 16).testBit i = w.testBit i := by
  change (w % 2^4).testBit i = _
  rw [Nat.testBit_mod_two_pow, decide_eq_true h, Bool.true_and]

set_option maxHeartbeats 1000000 in
theorem basic (w v : Nat) (hw : w < 16) (hv : v < 16)
    (d : digit w = digit v)
    (z : w.testBit 0 = v.testBit 0)
    (t : (m09 w).testBit 3 = (m09 v).testBit 3) :
    w.testBit 3 = v.testBit 3 ∧
    xor (w.testBit 1) (w.testBit 2) = xor (v.testBit 1) (v.testBit 2) := by
  have check : ∀ a b : Fin 16,
    digit a.val = digit b.val →
    a.val.testBit 0 = b.val.testBit 0 →
    (m09 a.val).testBit 3 = (m09 b.val).testBit 3 →
    a.val.testBit 3 = b.val.testBit 3 ∧
    xor (a.val.testBit 1) (a.val.testBit 2) = xor (b.val.testBit 1) (b.val.testBit 2) := by decide
  exact check ⟨w,hw⟩ ⟨v,hv⟩ d z t

theorem base (w v : Nat) (d : digit (w % 16) = digit (v % 16))
    (m : m09 w % 16 = m09 v % 16) :
    w.testBit 0 = v.testBit 0 ∧ w.testBit 3 = v.testBit 3 ∧
    xor (w.testBit 1) (w.testBit 2) = xor (v.testBit 1) (v.testBit 2) := by
  have z : (m09 w).testBit 0 = (m09 v).testBit 0 := by
    rw [← take (m09 w) 0 (by decide), ← take (m09 v) 0 (by decide), m]
  rw [corner, corner] at z
  have t : (m09 w).testBit 3 = (m09 v).testBit 3 := by
    rw [← take (m09 w) 3 (by decide), ← take (m09 v) 3 (by decide), m]
  rw [far, far] at t
  have hh := basic (w%16) (v%16) (by omega) (by omega) d
  simp only [far, take _ 0 (by decide), take _ 1 (by decide), take _ 2 (by decide), take _ 3 (by decide)] at hh
  exact ⟨z, hh z t⟩
end Low
