import Formelwerk.Erweiterungen
import B6b.CyclicGluing

namespace Werk

/-- Effect on the original B6b comparison numerator of multiplying both raw pairs
    by the same QFrac value. Denominators need not be reduced. -/
theorem B01_scale (x y factor : Q) :
    dif (mul x factor) (mul y factor) =
      dif x y * (factor.numerator * (factor.denominator.val : Int)) := by
  simp only [dif, raw, mul, GeometryGrammarV01.qfracMul, B6b.DIC.differenceNumerator,
    Int.ofNat_mul, Int.sub_mul]
  congr 1 <;> ac_rfl

/-- Conservation of the value comparison by an arbitrary rational multiplier. -/
theorem B01_scale_zero (x y factor : Q) (equal : dif x y = 0) :
    dif (mul x factor) (mul y factor) = 0 := by
  rw [B01_scale, equal, Int.zero_mul]

/-- Twice the signed area in integer coordinate units, accumulated edge by edge. -/
def polygonCounter (sx sy : Int) : Nat → Int
  | 0 => 0
  | n+1 => polygonCounter sx sy n + affineDet sx sy (point n) (point (n+1))

private theorem polygonCounter_scales (sx sy : Int) (n : Nat) :
    polygonCounter sx sy n = sx * sy * polygonCounter 1 1 n := by
  induction n with
  | zero => simp [polygonCounter]
  | succ n ih =>
    simp only [polygonCounter, ih, G01_07, Int.one_mul, Int.mul_add]

/-- The actual cross products of the transformed point list, including its closing edge. -/
theorem G01_07_counter (sx sy : Int) :
    polygonCounter sx sy 12 = sx * sy * 208 := by
  rw [polygonCounter_scales]
  rfl

/-- Coordinate denominators are 6 d_x and 6 d_y. Halving the determinant
    sum thus introduces the positive denominator 72 d_x d_y. -/
def measuredArea (a b : Q) : Q :=
  q (polygonCounter a.numerator b.numerator 12)
    (72*(a.denominator.val*b.denominator.val))
    (Nat.mul_pos (by decide) (Nat.mul_pos a.denominator.property b.denominator.property))

theorem G01_07_measured (a b : Q) :
    dif (measuredArea a b) (mul disc (mul a b)) = 0 := by
  apply (B01 _ _).2
  change polygonCounter a.numerator b.numerator 12 * _ =
    (208 * (a.numerator * b.numerator)) * _
  rw [G01_07_counter, Int.mul_comm (a.numerator * b.numerator) 208]
  rfl

/-- The area of the fixed twelve-node carrier scales in both coordinates,
    for all rational axis factors. -/
theorem G01_07_scaled (a b : Q) :
    dif (mul disc (mul a b)) (mul (q 26 9) (mul a b)) = 0 :=
  B01_scale_zero _ _ _ G01_06.2

/-- Scaling the unit carrier by radius and extruding by height preserves its
    cross-product value certificate for all rational inputs. -/
theorem G02_04_scaled (r h : Q) :
    dif (mul (mul disc (sq r)) h) (mul (mul (q 26 9) (sq r)) h) = 0 :=
  B01_scale_zero _ _ _ (B01_scale_zero _ _ _ G01_06.2)

private theorem mul_assoc (x y z : Q) : mul (mul x y) z = mul x (mul y z) := by
  simp only [mul, GeometryGrammarV01.qfracMul, Int.mul_assoc, Nat.mul_assoc]

/-- The measured unit coefficient gives the frustum coefficient for any three
    rational inputs, including a cone with one radius zero. -/
theorem G02_06_scaled (r s h : Q) :
    dif (frustum r s h) (mul (mul (q 26 27) h) (add (add (sq r) (mul r s)) (sq s))) = 0 := by
  unfold frustum third
  rw [← mul_assoc, ← mul_assoc (q 1 3) disc h]
  exact B01_scale_zero _ _ _ (B01_scale_zero _ _ _ (by decide))

/-- The ball volume in the stated slice model agrees with its reduced coefficient
    for arbitrary rational radius. -/
theorem G02_07_scaled (r : Q) :
    dif (ball r) (mul (q 104 27) (mul (sq r) r)) = 0 := by
  unfold ball third
  rw [← mul_assoc]
  exact B01_scale_zero _ _ _ (by decide)

/-- Transport the verified torus coefficients through both arbitrary rational
    dimensions in the coefficient model used by the source list. -/
theorem G02_09_scaled (rMajor rMinor : Q) :
    dif (mul (mul (q 2) (sq disc)) (mul rMajor (sq rMinor)))
        (mul (q 1352 81) (mul rMajor (sq rMinor))) = 0 ∧
    dif (mul (mul (q 4) (sq disc)) (mul rMajor rMinor))
        (mul (q 2704 81) (mul rMajor rMinor)) = 0 :=
  ⟨B01_scale_zero _ _ _ G02_09.1, B01_scale_zero _ _ _ G02_09.2.1⟩

/-- A wired run supplies one port map in each direction on the same finite
    index type. The original integrality condition and both return paths are checked. -/
def closedAccept {n : Nat} (r : B6b.PortBridge.Run) (f g : Fin n → Fin n) : Bool :=
  (B6b.PortBridge.project r).accepted &&
    decide (∀ j, g (f j) = j) && decide (∀ i, f (g i) = i)

theorem R12_03_closed_iff {n : Nat} (r : B6b.PortBridge.Run) (f g : Fin n → Fin n) :
    closedAccept r f g = true ↔
      (∀ j, B6b.PortBridge.IntegralAt r j) ∧
      (∀ j, g (f j) = j) ∧ (∀ i, f (g i) = i) := by
  simp [closedAccept, B6b.PortBridge.accepts_iff, and_assoc]

open B6b.MatchedPortGluing B6b.CyclicGluing

/-- On the release's rooted simple ring, every remaining end is consumed
    exactly when the return seam accounts for the complete free inventory. -/
theorem R12_03_ring {s} {n : Network s} {p : RingPlan} (h : ReadyToClose n p) :
    (freeCount (closeRing n p h) = 0 ↔ freeCount n = 2 * p.returning.length) ∧
    (∀ role key, uses key (inventory role (closeRing n p h)) ≤ 1) := by
  have count := two_ports_per_return h
  constructor
  · constructor
    · intro exhausted
      simpa only [exhausted, Nat.zero_add] using count.symm
    · intro balanced
      apply Nat.add_right_cancel (m := 2 * p.returning.length)
      simpa only [Nat.zero_add] using count.trans balanced
  · exact fun role key => no_role_alias h role key

end Werk
