import Lean
import GEO_CommonDenom

namespace Block3_4

open GeometryGrammarV01

/-- SPECIFIED: vectors on the exact rational L-infinity unit-cube boundary.
The radius numerator must equal the shared positive denominator. The zero
vector is excluded because every represented denominator is strictly positive. -/
def AdmissibleProjectionDomain :=
  { u : Vec3QFrac // cubeRadiusNumerator u = u.denominator.val }

/-- SPECIFIED: a typed direction code with one exact shared positive denominator. -/
structure ScaleDirectionCode where
  xNumerator : Int
  yNumerator : Int
  zNumerator : Int
  denominator : PositiveDenominator
  deriving DecidableEq, Repr

/-- SPECIFIED: forget the scale field of `cubeProject` and retain its three
exact normalized coordinate numerators over their common positive denominator. -/
def scaleDirectionProject (u : Vec3QFrac) : ScaleDirectionCode :=
  let code := cubeProject u
  ⟨code.px.numerator, code.py.numerator, code.pz.numerator, code.px.denominator⟩

/-- SPECIFIED: on the admissible unit-boundary code, the inverse reads the
three direction numerators and their shared denominator as a rational vector. -/
def reconstructFromProjection (code : ScaleDirectionCode) : Vec3QFrac :=
  ⟨code.xNumerator, code.yNumerator, code.zNumerator, code.denominator⟩

/-- PROVED: the scale-direction code of every admissible vector reconstructs
the original typed `Vec3QFrac` exactly, including its shared denominator. -/
theorem admissible_projection_reconstruction (u : AdmissibleProjectionDomain) :
    reconstructFromProjection (scaleDirectionProject u.1) = u.1 := by
  rcases u with ⟨u, hu⟩
  cases u with
  | mk x y z d =>
      have hu' : max x.natAbs (max y.natAbs z.natAbs) = d.val := by
        simpa [cubeRadiusNumerator] using hu
      have hr : max x.natAbs (max y.natAbs z.natAbs) ≠ 0 := by
        rw [hu']
        exact Nat.ne_of_gt d.property
      have hd : d.val ≠ 0 := Nat.ne_of_gt d.property
      simp [reconstructFromProjection, scaleDirectionProject, cubeProject,
        projectCoordinate, cubeRadiusNumerator, hu', hr, hd]

/-- PROVED: the unit-boundary domain implies exact scale one in value form. -/
theorem admissible_radius_same_value (u : AdmissibleProjectionDomain) :
    qfracSameValue (cubeRadius u.1) ⟨1, ⟨1, by decide⟩⟩ := by
  rcases u with ⟨u, hu⟩
  cases u with
  | mk x y z d =>
      have hu' : max x.natAbs (max y.natAbs z.natAbs) = d.val := by
        simpa [cubeRadiusNumerator] using hu
      simpa [cubeRadius, cubeRadiusNumerator, qfracSameValue] using
        congrArg Int.ofNat hu'

/-- SPECIFIED: a concrete nontrivial admissible rational vector on the unit
cube boundary. -/
def admissibleExample : AdmissibleProjectionDomain :=
  ⟨⟨2, -1, 1, ⟨2, by decide⟩⟩, by decide⟩

/-- PROVED: the concrete nontrivial 3D vector is reconstructed exactly. -/
theorem admissible_example_check :
    reconstructFromProjection (scaleDirectionProject admissibleExample.1) =
      admissibleExample.1 := by
  exact admissible_projection_reconstruction admissibleExample

/-- SPECIFIED: two distinct raw vectors with the same integer numerators but
different shared denominators; both lie outside the admissible unit boundary. -/
def outsideExampleA : Vec3QFrac := ⟨2, 0, 0, ⟨1, by decide⟩⟩
def outsideExampleB : Vec3QFrac := ⟨2, 0, 0, ⟨3, by decide⟩⟩

/-- PROVED: the first collision witness is outside the admissible domain. -/
theorem outsideExampleA_not_admissible :
    cubeRadiusNumerator outsideExampleA ≠ outsideExampleA.denominator.val := by decide

/-- PROVED: the second collision witness is outside the admissible domain. -/
theorem outsideExampleB_not_admissible :
    cubeRadiusNumerator outsideExampleB ≠ outsideExampleB.denominator.val := by decide

/-- PROVED: the two outside-domain vectors are distinct as typed raw states. -/
theorem outsideExamples_distinct : outsideExampleA ≠ outsideExampleB := by decide

/-- PROVED: discarding scale maps both outside-domain witnesses to exactly the
same direction code. This records the precise information loss beyond the
declared unit-boundary domain. -/
theorem outsideExamples_collide :
    scaleDirectionProject outsideExampleA = scaleDirectionProject outsideExampleB := by
  decide

/-- PROVED: the explicit outside-domain collision is also a non-injectivity
counterexample for the scale-direction projection. -/
theorem outside_projection_not_injective :
    ∃ a b : Vec3QFrac,
      cubeRadiusNumerator a ≠ a.denominator.val ∧
      cubeRadiusNumerator b ≠ b.denominator.val ∧
      a ≠ b ∧ scaleDirectionProject a = scaleDirectionProject b := by
  exact ⟨outsideExampleA, outsideExampleB, outsideExampleA_not_admissible,
    outsideExampleB_not_admissible, outsideExamples_distinct, outsideExamples_collide⟩

end Block3_4
