import Block6_1.SelectedCellIncidence

/-!
Cross-cell shared-face aggregation for the selected 3×3×3 B4 carrier.

The selected cell is `(0,0,1)`. Its available direct neighbors are `+x`,
`+y`, and `-z`. For each neighbor and each of the two triangular halves of
the square interface, this module binds B4's exact face tags and orientation
signs to the B6 tuple normalizer. This is a finite local theorem, not a global
cell-complex or arbitrary-neighbor theorem.
-/

namespace Block6_1

open Block4_1
open GeometryGrammarV01

private def b62CrossSelected : Block2_3.CubeCell 2 2 2 :=
  (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩)

private def b62CrossLowerZ : Block2_3.CubeCell 2 2 2 :=
  (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)

private def b62CrossNeighborX : Block2_3.CubeCell 2 2 2 :=
  cellNextX b62CrossSelected (by decide)

private def b62CrossNeighborY : Block2_3.CubeCell 2 2 2 :=
  cellNextY b62CrossSelected (by decide)

private def b62CrossSourceCell (axis : Axis3) : Block2_3.CubeCell 2 2 2 :=
  match axis with
  | .x => b62CrossSelected
  | .y => b62CrossSelected
  | .z => b62CrossLowerZ

private def b62CrossTargetCell (axis : Axis3) : Block2_3.CubeCell 2 2 2 :=
  match axis with
  | .x => b62CrossNeighborX
  | .y => b62CrossNeighborY
  | .z => b62CrossSelected

private def b62CrossWeight (order : AxisOrder3) : Int :=
  if kuhnPositive order then 1 else -1

private def b62CrossSourceOrder (axis : Axis3) (half : Bool) : AxisOrder3 :=
  (boundaryFaceTag axis true half).1

private def b62CrossTargetOrder (axis : Axis3) (half : Bool) : AxisOrder3 :=
  (boundaryFaceTag axis false half).1

private def b62CrossSourceTet (axis : Axis3) (half : Bool) : B62NormTetra :=
  globalTetrahedronVertices
    (b62CrossSourceCell axis, b62CrossSourceOrder axis half)

private def b62CrossTargetTet (axis : Axis3) (half : Bool) : B62NormTetra :=
  globalTetrahedronVertices
    (b62CrossTargetCell axis, b62CrossTargetOrder axis half)

private def b62CrossSourceFace (axis : Axis3) (half : Bool) : B62NormTriangle :=
  let face := liftLocalFace (b62CrossSourceCell axis)
    (boundaryFaceLocal axis true half)
  (face.a, face.b, face.c)

private def b62CrossTargetFace (axis : Axis3) (half : Bool) : B62NormTriangle :=
  let face := liftLocalFace (b62CrossTargetCell axis)
    (boundaryFaceLocal axis false half)
  (face.a, face.b, face.c)

private def b62CrossPairBoundary (axis : Axis3) (half : Bool) :
    IntegerChain B62NormTriangle :=
  b62NormalizeTriangleChain
    (boundary3
      (b62NormalizeTetrahedronChain
        ⟨[(b62CrossWeight (b62CrossSourceOrder axis half),
            b62CrossSourceTet axis half),
          (b62CrossWeight (b62CrossTargetOrder axis half),
            b62CrossTargetTet axis half)]⟩))

private def b62CrossCoreHit (tetra : B62NormTetra) : Bool :=
  let core : B62NormVertex :=
    (⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩)
  decide (core = tetra.1 ∨ core = tetra.2.1 ∨
    core = tetra.2.2.1 ∨ core = tetra.2.2.2)

inductive B62CrossCellFaceClass where
  | retainedInterior
  | removedStar
  deriving DecidableEq, Repr

def b62CrossCellFaceClassify (axis : Axis3) (half : Bool) :
    B62CrossCellFaceClass :=
  if b62CrossCoreHit (b62CrossSourceTet axis half) ||
      b62CrossCoreHit (b62CrossTargetTet axis half) then
    .removedStar
  else
    .retainedInterior

/-- B4's source and target tags identify exactly the same ordered triangle
vertices for all six selected cross-cell interface halves. -/
theorem b62_selected_cross_cell_shared_face_vertices
    (axis : Axis3) (half : Bool) :
    b62CrossSourceFace axis half = b62CrossTargetFace axis half := by
  cases axis <;> cases half <;> decide

/-- The two induced B4 boundary coefficients on an adjacent-cell interface
are opposite, by the frozen B4 orientation theorem. -/
theorem b62_selected_cross_cell_b4_signs_cancel
    (axis : Axis3) (half : Bool) :
    boundaryFaceSign axis true half = -boundaryFaceSign axis false half := by
  exact kuhn_shared_boundary_orientation_cancels axis half

/-- After applying the B6 tetrahedron and triangle normalizers to the full
two-tetrahedron boundary, the coefficient of the common canonical triangle
is zero for each of the six selected neighbor-face pairs. -/
theorem b62_selected_cross_cell_normalized_face_cancels
    (axis : Axis3) (half : Bool) :
    chainCoefficient (b62CrossPairBoundary axis half)
      (b62SortTriangle (b62CrossSourceFace axis half)) = 0 := by
  cases axis <;> cases half <;> decide

/-- Complete retention table: two shared faces lie between retained
tetrahedra; the other four lie wholly in the removed core star. There is no
mixed retained/removed pair among these six selected cross-cell halves. -/
theorem b62_selected_cross_cell_retention_table :
    b62CrossCellFaceClassify .x false = .removedStar ∧
    b62CrossCellFaceClassify .x true = .retainedInterior ∧
    b62CrossCellFaceClassify .y false = .removedStar ∧
    b62CrossCellFaceClassify .y true = .retainedInterior ∧
    b62CrossCellFaceClassify .z false = .removedStar ∧
    b62CrossCellFaceClassify .z true = .removedStar := by
  decide

/-- The retained-neighbor subset is exactly the `+x` and `+y` upper halves. -/
theorem b62_selected_cross_cell_retained_subset
    (axis : Axis3) (half : Bool) :
    b62CrossCellFaceClassify axis half = .retainedInterior ↔
      (axis = .x ∧ half = true) ∨ (axis = .y ∧ half = true) := by
  cases axis <;> cases half <;> decide

end Block6_1
