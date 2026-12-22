import GEO_CommonDenom

namespace GeometryGrammarV01

/-- One row of the 4×4 rational grid, stored as four integer numerators. -/
structure QuadraltrixRow4 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

/-- The sixteen cells of a 4×4 matrix, represented by four four-cell rows over
    one shared positive rational denominator. Any finite rational 4×4 matrix
    can be represented after an exact common-denominator lift. -/
structure Quadraltrix16 where
  row0 : QuadraltrixRow4
  row1 : QuadraltrixRow4
  row2 : QuadraltrixRow4
  row3 : QuadraltrixRow4
  denominator : PositiveDenominator
  deriving DecidableEq, Repr

/-- East-west contrast after the balanced center terms cancel: right pair minus
    left pair. The retained `z0` argument records the center used at the input
    interface; its coefficient is zero in this contrast. -/
def quadraltrixRowEastWest (r : QuadraltrixRow4) (_z0 : Int) : Int :=
  (r.c + r.d) - (r.a + r.b)

/-- Raw four-cell row total. In the north-south contrast, the two positive and
    two negative row totals cancel all eight center terms. -/
def quadraltrixRowTotal (r : QuadraltrixRow4) (_z0 : Int) : Int :=
  (r.a + r.b) + (r.c + r.d)

/-- Horizontal contrast: the right two columns minus the left two columns,
    accumulated over all four rows. -/
def quadraltrix16Axis1 (m : Quadraltrix16) (z0 : Int) : Int :=
  quadraltrixRowEastWest m.row0 z0 + quadraltrixRowEastWest m.row1 z0 +
    quadraltrixRowEastWest m.row2 z0 + quadraltrixRowEastWest m.row3 z0

/-- Vertical contrast: the top two rows minus the bottom two rows. -/
def quadraltrix16Axis2 (m : Quadraltrix16) (z0 : Int) : Int :=
  (quadraltrixRowTotal m.row0 z0 + quadraltrixRowTotal m.row1 z0) -
    (quadraltrixRowTotal m.row2 z0 + quadraltrixRowTotal m.row3 z0)

/-- Radial contrast: the four corner cells minus the four cells of the 2×2
    inner core, after subtracting the movable center from each selected cell. -/
def quadraltrix16Axis3 (m : Quadraltrix16) (_z0 : Int) : Int :=
  ((m.row0.a + m.row0.d) + (m.row3.a + m.row3.d)) -
    ((m.row1.b + m.row1.c) + (m.row2.b + m.row2.c))

/-- Exact integer-numerator form of the three linear contrasts. -/
def quadraltrix16Contrasts (m : Quadraltrix16) (z0 : Int) : Int × Int × Int :=
  (quadraltrix16Axis1 m z0, quadraltrix16Axis2 m z0, quadraltrix16Axis3 m z0)

/-- The 16-to-3 projection. All sixteen matrix entries and the movable center
    use the matrix's shared positive denominator, so the resulting vector is
    already in `Vec3QFrac` form without approximation. -/
def Pi16to3 (m : Quadraltrix16) (z0 : Int) : Vec3QFrac :=
  ⟨quadraltrix16Axis1 m z0, quadraltrix16Axis2 m z0,
    quadraltrix16Axis3 m z0, m.denominator⟩

theorem quadraltrixRowEastWest_null_shift (r : QuadraltrixRow4)
    (z0 c : Int) :
    quadraltrixRowEastWest r (z0 + c) = quadraltrixRowEastWest r z0 := by
  rfl

/-- The first contrast is invariant under every axial translation of z0 on
    the shared grid. -/
theorem quadraltrix16_axis1_null_shift (m : Quadraltrix16)
    (z0 c : Int) :
    quadraltrix16Axis1 m (z0 + c) = quadraltrix16Axis1 m z0 := by
  rfl

/-- The second contrast is invariant because two rows with coefficient +1 and
    two with coefficient -1 cancel the common center shift. -/
theorem quadraltrix16_axis2_null_shift (m : Quadraltrix16)
    (z0 c : Int) :
    quadraltrix16Axis2 m (z0 + c) = quadraltrix16Axis2 m z0 := by
  rfl

/-- The third contrast is invariant because it compares four centered corners
    against four centered inner cells. -/
theorem quadraltrix16_axis3_null_shift (m : Quadraltrix16)
    (z0 c : Int) :
    quadraltrix16Axis3 m (z0 + c) = quadraltrix16Axis3 m z0 := by
  rfl

/-- All three projected numerator coordinates are unchanged when the movable
    center shifts by any integer number of shared-grid steps. -/
theorem quadraltrix16_map_null_shift_coordinates (m : Quadraltrix16)
    (z0 c : Int) :
    (Pi16to3 m (z0 + c)).xNumerator = (Pi16to3 m z0).xNumerator ∧
    (Pi16to3 m (z0 + c)).yNumerator = (Pi16to3 m z0).yNumerator ∧
    (Pi16to3 m (z0 + c)).zNumerator = (Pi16to3 m z0).zNumerator := by
  exact ⟨quadraltrix16_axis1_null_shift m z0 c,
    quadraltrix16_axis2_null_shift m z0 c,
    quadraltrix16_axis3_null_shift m z0 c⟩

/-- Direct connection of the 16-cell projection to the cube projection's
    exact scale-recovery result. -/
theorem quadraltrix16_cubeScale_recovery (m : Quadraltrix16) (z0 : Int) :
    qfracSameValue
        (qfracMul (cubeProject (Pi16to3 m z0)).rho
          (cubeProject (Pi16to3 m z0)).px)
        ⟨(Pi16to3 m z0).xNumerator, m.denominator⟩ ∧
    qfracSameValue
        (qfracMul (cubeProject (Pi16to3 m z0)).rho
          (cubeProject (Pi16to3 m z0)).py)
        ⟨(Pi16to3 m z0).yNumerator, m.denominator⟩ ∧
    qfracSameValue
        (qfracMul (cubeProject (Pi16to3 m z0)).rho
          (cubeProject (Pi16to3 m z0)).pz)
        ⟨(Pi16to3 m z0).zNumerator, m.denominator⟩ := by
  exact cubeScale_recovery (Pi16to3 m z0)

end GeometryGrammarV01
