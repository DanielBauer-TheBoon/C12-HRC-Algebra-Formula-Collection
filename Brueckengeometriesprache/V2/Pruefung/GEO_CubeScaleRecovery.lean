import GEO_QFracBridge

namespace GeometryGrammarV01

/-- Rational 3D vector with a shared positive denominator. This keeps the cube
    radius and all projected coordinates exact as QFrac pairs. -/
structure Vec3QFrac where
  xNumerator : Int
  yNumerator : Int
  zNumerator : Int
  denominator : PositiveDenominator
  deriving DecidableEq, Repr

/-- Numerator of the exact L-infinity radius on the common-denominator grid. -/
def cubeRadiusNumerator (u : Vec3QFrac) : Nat :=
  max u.xNumerator.natAbs (max u.yNumerator.natAbs u.zNumerator.natAbs)

/-- The rational L-infinity radius, represented without reduction. -/
def cubeRadius (u : Vec3QFrac) : QFrac :=
  ⟨Int.ofNat (cubeRadiusNumerator u), u.denominator⟩

/-- Projection of one rational coordinate to the unit cube. The zero case uses
    exact zero over one; the nonzero case stores coordinate/radius as a pair. -/
def projectCoordinate (n : Int) (rhoNum : Nat) : QFrac :=
  if h : rhoNum = 0 then ⟨0, ⟨1, by decide⟩⟩
  else ⟨n, ⟨rhoNum, Nat.pos_of_ne_zero h⟩⟩

/-- Multiplication of unreduced exact fraction pairs. -/
def qfracMul (a b : QFrac) : QFrac :=
  ⟨a.numerator * b.numerator,
    ⟨a.denominator.val * b.denominator.val,
      Nat.mul_pos a.denominator.property b.denominator.property⟩⟩

/-- Equality of rational values represented by possibly unreduced QFrac pairs. -/
def qfracSameValue (a b : QFrac) : Prop :=
  a.numerator * Int.ofNat b.denominator.val =
    b.numerator * Int.ofNat a.denominator.val

/-- The full cube code retains the rational radius and three normalized pairs. -/
structure CubeScaleCode where
  rho : QFrac
  px : QFrac
  py : QFrac
  pz : QFrac
  deriving DecidableEq, Repr

/-- Exact rational cube projection. -/
def cubeProject (u : Vec3QFrac) : CubeScaleCode :=
  let r := cubeRadiusNumerator u
  ⟨cubeRadius u, projectCoordinate u.xNumerator r,
    projectCoordinate u.yNumerator r, projectCoordinate u.zNumerator r⟩

/-- A zero radius numerator forces all coordinates to vanish. -/
theorem cubeRadius_zero_coordinates (u : Vec3QFrac)
    (h : cubeRadiusNumerator u = 0) :
    u.xNumerator = 0 ∧ u.yNumerator = 0 ∧ u.zNumerator = 0 := by
  cases u with
  | mk x y z d =>
    change max x.natAbs (max y.natAbs z.natAbs) = 0 at h
    have hxle : x.natAbs ≤ max x.natAbs (max y.natAbs z.natAbs) :=
      Nat.le_max_left _ _
    have hyle : y.natAbs ≤ max x.natAbs (max y.natAbs z.natAbs) :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hzle : z.natAbs ≤ max x.natAbs (max y.natAbs z.natAbs) :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    rw [h] at hxle hyle hzle
    have hx0 : x.natAbs = 0 := Nat.eq_zero_of_le_zero hxle
    have hy0 : y.natAbs = 0 := Nat.eq_zero_of_le_zero hyle
    have hz0 : z.natAbs = 0 := Nat.eq_zero_of_le_zero hzle
    exact ⟨Int.natAbs_eq_zero.mp hx0, Int.natAbs_eq_zero.mp hy0,
      Int.natAbs_eq_zero.mp hz0⟩

/-- The rational cube radius is positive exactly when at least one coordinate
    numerator is nonzero. -/
theorem cubeRadiusNumerator_pos_of_nonzero (u : Vec3QFrac)
    (h : u.xNumerator ≠ 0 ∨ u.yNumerator ≠ 0 ∨ u.zNumerator ≠ 0) :
    0 < cubeRadiusNumerator u := by
  apply Nat.pos_of_ne_zero
  intro hr
  have hz := cubeRadius_zero_coordinates u hr
  rcases h with hx | hy | hz'
  · exact hx hz.1
  · exact hy hz.2.1
  · exact hz' hz.2.2

/-- A finite maximum is attained by at least one of the three coordinates. -/
theorem cubeRadiusNumerator_is_coordinate (u : Vec3QFrac) :
    cubeRadiusNumerator u = u.xNumerator.natAbs ∨
    cubeRadiusNumerator u = u.yNumerator.natAbs ∨
    cubeRadiusNumerator u = u.zNumerator.natAbs := by
  cases u with
  | mk x y z d =>
    dsimp [cubeRadiusNumerator]
    by_cases hx : x.natAbs ≤ max y.natAbs z.natAbs
    · by_cases hy : y.natAbs ≤ z.natAbs
      · right; right
        calc
          max x.natAbs (max y.natAbs z.natAbs) = max y.natAbs z.natAbs :=
            Nat.max_eq_right hx
          _ = z.natAbs := Nat.max_eq_right hy
      · right; left
        have hy' : z.natAbs ≤ y.natAbs := Nat.le_of_lt (Nat.not_le.mp hy)
        calc
          max x.natAbs (max y.natAbs z.natAbs) = max y.natAbs z.natAbs :=
            Nat.max_eq_right hx
          _ = y.natAbs := Nat.max_eq_left hy'
    · left
      exact Nat.max_eq_left (Nat.le_of_lt (Nat.not_le.mp hx))

/-- Scaling a projected coordinate by the retained rational radius recovers its
    exact original QFrac value, including the zero-coordinate case. -/
theorem projectCoordinate_scale_recovers (n : Int) (rhoNum : Nat)
    (denominator : PositiveDenominator)
    (hzero : rhoNum = 0 → n = 0) :
    qfracSameValue
      (qfracMul ⟨Int.ofNat rhoNum, denominator⟩ (projectCoordinate n rhoNum))
      ⟨n, denominator⟩ := by
  by_cases hr : rhoNum = 0
  · subst rhoNum
    have hn := hzero rfl
    subst n
    simp [qfracSameValue, qfracMul, projectCoordinate]
  · simp [qfracSameValue, qfracMul, projectCoordinate, hr,
      Int.ofNat_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- Lossless scale recovery on all three rational coordinates. Equality is
    rational-value equality by cross multiplication; the stored QFrac pairs are
    deliberately not normalized. -/
theorem cubeScale_recovery (u : Vec3QFrac) :
    qfracSameValue (qfracMul (cubeProject u).rho (cubeProject u).px)
      ⟨u.xNumerator, u.denominator⟩ ∧
    qfracSameValue (qfracMul (cubeProject u).rho (cubeProject u).py)
      ⟨u.yNumerator, u.denominator⟩ ∧
    qfracSameValue (qfracMul (cubeProject u).rho (cubeProject u).pz)
      ⟨u.zNumerator, u.denominator⟩ := by
  have hxzero : cubeRadiusNumerator u = 0 → u.xNumerator = 0 :=
    fun h => (cubeRadius_zero_coordinates u h).1
  have hyzero : cubeRadiusNumerator u = 0 → u.yNumerator = 0 :=
    fun h => (cubeRadius_zero_coordinates u h).2.1
  have hzzero : cubeRadiusNumerator u = 0 → u.zNumerator = 0 :=
    fun h => (cubeRadius_zero_coordinates u h).2.2
  exact ⟨projectCoordinate_scale_recovers u.xNumerator
      (cubeRadiusNumerator u) u.denominator hxzero,
    projectCoordinate_scale_recovers u.yNumerator
      (cubeRadiusNumerator u) u.denominator hyzero,
    projectCoordinate_scale_recovers u.zNumerator
      (cubeRadiusNumerator u) u.denominator hzzero⟩

/-- Every projected coordinate is inside the closed unit cube, expressed as an
    exact numerator-absolute-value bound against its positive denominator. -/
theorem cubeProject_within_cube (u : Vec3QFrac) :
    (cubeProject u).px.numerator.natAbs ≤ (cubeProject u).px.denominator.val ∧
    (cubeProject u).py.numerator.natAbs ≤ (cubeProject u).py.denominator.val ∧
    (cubeProject u).pz.numerator.natAbs ≤ (cubeProject u).pz.denominator.val := by
  by_cases hr : cubeRadiusNumerator u = 0
  · have hz := cubeRadius_zero_coordinates u hr
    simp [cubeProject, projectCoordinate, hr, hz]
  · have hx : u.xNumerator.natAbs ≤ cubeRadiusNumerator u :=
      Nat.le_max_left _ _
    have hy : u.yNumerator.natAbs ≤ cubeRadiusNumerator u :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hz : u.zNumerator.natAbs ≤ cubeRadiusNumerator u :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    simp [cubeProject, projectCoordinate, hr, hx, hy, hz]

/-- Every nonzero projected point touches a cube face: some coordinate has
    absolute numerator exactly equal to its positive denominator. -/
theorem cubeProject_touches_boundary (u : Vec3QFrac)
    (hr : 0 < cubeRadiusNumerator u) :
    (cubeProject u).px.numerator.natAbs = (cubeProject u).px.denominator.val ∨
    (cubeProject u).py.numerator.natAbs = (cubeProject u).py.denominator.val ∨
    (cubeProject u).pz.numerator.natAbs = (cubeProject u).pz.denominator.val := by
  have hrne : cubeRadiusNumerator u ≠ 0 := Nat.ne_of_gt hr
  rcases cubeRadiusNumerator_is_coordinate u with hx | hy | hz
  · left
    simpa [cubeProject, projectCoordinate, hrne] using hx.symm
  · right
    left
    simpa [cubeProject, projectCoordinate, hrne] using hy.symm
  · right
    right
    simpa [cubeProject, projectCoordinate, hrne] using hz.symm

/-- The radius field in the code is exactly the defined rational cube radius. -/
theorem cubeProject_radius_exact (u : Vec3QFrac) :
    (cubeProject u).rho = cubeRadius u := by
  rfl

end GeometryGrammarV01
