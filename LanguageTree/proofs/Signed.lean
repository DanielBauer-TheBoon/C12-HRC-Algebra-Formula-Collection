import Std

/- LK1. Integer numerators with explicit denominators.
   The series limit and partial sum are inputs to this sign check.
   No infinite-series argument or trigonometric oracle is used. -/
namespace Signed

/-- Numerator of a/b minus c/d, expressed over the common denominator b*d.
    It has the sign of the difference when b and d are positive. -/
def cross (a b c d : Int) := a*d - c*b

theorem reverse (a b c d : Int) :
    cross c d a b = -cross a b c d := by
  unfold cross
  rw [Int.neg_sub]

theorem negative_iff (a b c d : Int) :
    cross a b c d < 0 ↔ a*d < c*b := by
  unfold cross
  constructor <;> intro h <;> omega

/-- R09.01. First direction as in Werk.R09_01, opposite direction as in
    Tafel.R09_01. Both denominators have value +12. -/
theorem signedRemainder :
    (cross 2 3 3 4, (3: Int)*4) = (-1,12) ∧
    (cross 3 4 2 3, (4: Int)*3) = (1,12) ∧
    cross 2 3 3 4 + cross 3 4 2 3 = 0 := by decide

/-- For ratio -1/2, R = -1/8 - R/2 becomes 12*n = -d for R=n/d.
    A signed rational tail satisfies it in exactly the class -1/12. -/
theorem tailEquation (n d : Int) (hd : 0 < d) :
    (8*n = -d - 4*n ↔ cross n d (-1) 12 = 0) ∧
    (8*n = -d - 4*n → n < 0) := by
  unfold cross
  exact ⟨⟨by intro h; omega, by intro h; omega⟩, by intro h; omega⟩

theorem squareNonnegative (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have m : 0 ≤ -x := by omega
    simpa only [Int.neg_mul_neg] using Int.mul_nonneg m m

/-- V14. For a common denominator q > 0, the displacement of the points
    (t/q,0,0) and (0,s/q,2) has this squared numerator over q*q. -/
def squared (t s q : Int) := t*t + (-s)*(-s) + (-2*q)*(-2*q)

theorem displacement (t s q : Int) :
    squared t s q = t*t + s*s + 4*(q*q) := by
  unfold squared
  rw [Int.neg_mul_neg]
  have z : (-2*q)*(-2*q) = 4*(q*q) := by
    rw [Int.mul_assoc,← Int.mul_assoc q (-2) q,Int.mul_comm q (-2),
      Int.mul_assoc (-2) q q,← Int.mul_assoc]
    rfl
  rw [z]

theorem minimum (t s q : Int) (hq : 0 < q) :
    0 < q*q ∧ 4*(q*q) ≤ squared t s q ∧
    (squared t s q = 4*(q*q) ↔ t = 0 ∧ s = 0) := by
  rw [displacement]
  have ht := squareNonnegative t
  have hs := squareNonnegative s
  refine ⟨Int.mul_pos hq hq,by omega,?_⟩
  constructor
  · intro h
    have t0 := Int.mul_eq_zero.mp (show t*t = 0 by omega)
    have s0 := Int.mul_eq_zero.mp (show s*s = 0 by omega)
    exact ⟨t0.elim id id,s0.elim id id⟩
  · rintro ⟨rfl,rfl⟩
    omega

/-- G01.06. The two oriented triangles use the common divisor 2*6*6. -/
def det (x y u v : Int) := x*v - y*u

theorem sectors :
    det 6 0 5 3 = 18 ∧ det 5 3 3 5 = 16 ∧
    cross (det 6 0 5 3) 72 1 4 = 0 ∧ cross (det 5 3 3 5) 72 2 9 = 0 := by decide

/-- A ray at 30 degrees from the positive x-axis would satisfy x^2 = 3*y^2.
    Only the failure of this algebraic criterion is checked here. -/
theorem rayFails :
    3*(3 : Int)^2 = 27 ∧ (5 : Int)^2 = 25 ∧
    3*(3 : Int)^2 ≠ (5 : Int)^2 := by decide

end Signed
