import Digits
import Slice

/- Consequences of equal S00 symbols within a single four-bit slice.
   The case distinction is made only on the two outer bits. -/
namespace Shape
open Observation Nib

def parity (x : Nat) := xor (x.testBit 1) (x.testBit 2)

set_option maxHeartbeats 1500000 in
theorem localTable : ∀ x y : Fin 16, digit x.val = digit y.val →
    (x.val.testBit 0 ≠ y.val.testBit 0 → parity x.val = true ∧ parity y.val = true) ∧
    (x.val.testBit 0 = y.val.testBit 0 → x.val.testBit 3 ≠ y.val.testBit 3 →
      x.val.testBit 0 = false ∧ parity x.val ≠ parity y.val) ∧
    (x.val.testBit 0 = y.val.testBit 0 → x.val.testBit 3 = y.val.testBit 3 →
      parity x.val = parity y.val) := by decide

theorem casesAt (w v i : Nat) (hw : w < 65536) (hv : v < 65536) (hi' : i < 4)
    (s : s00 w = s00 v) :
    (lo w i ≠ lo v i → a w i = true ∧ a v i = true) ∧
    (lo w i = lo v i → hi w i ≠ hi v i → lo w i = false ∧ a w i ≠ a v i) ∧
    (lo w i = lo v i → hi w i = hi v i → a w i = a v i) := by
  have t := localTable ⟨Digits.slice w i,Nat.mod_lt _ (by decide)⟩
      ⟨Digits.slice v i,Nat.mod_lt _ (by decide)⟩ (Digits.same w v i hw hv hi' s)
  simp only [parity, Digits.bit _ _ 0 (by decide), Digits.bit _ _ 1 (by decide),
    Digits.bit _ _ 2 (by decide), Digits.bit _ _ 3 (by decide), Nat.add_zero] at t
  exact t

theorem lowFlip (w v i : Nat) (hw : w < 65536) (hv : v < 65536) (hi' : i < 4)
    (s : s00 w = s00 v) (h : lo w i ≠ lo v i) :
    a w i = true ∧ a v i = true :=
  (casesAt w v i hw hv hi' s).1 h

theorem highFlip (w v i : Nat) (hw : w < 65536) (hv : v < 65536) (hi' : i < 4)
    (s : s00 w = s00 v) (e : lo w i = lo v i) (h : hi w i ≠ hi v i) :
    lo w i = false ∧ a w i ≠ a v i :=
  (casesAt w v i hw hv hi' s).2.1 e h

theorem fixed (w v i : Nat) (hw : w < 65536) (hv : v < 65536) (hi' : i < 4)
    (s : s00 w = s00 v) (e : lo w i = lo v i) (h : hi w i = hi v i) :
    a w i = a v i :=
  (casesAt w v i hw hv hi' s).2.2 e h

end Shape
