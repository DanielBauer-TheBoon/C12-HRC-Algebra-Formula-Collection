import Block6_1.SharedFaceAggregation

/-!
Complete within-cell incidence table for the six B4 Kuhn orders in the
selected punctured 3×3×3 cube. The module distinguishes all internal face
pairs, external square faces, retained tetrahedra, and the removed core star.
-/

namespace Block6_1

open Block4_1
open GeometryGrammarV01

private def b62IncidenceCell : Block2_3.CubeCell 2 2 2 :=
  (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩)

private def b62IncidenceCore : B62NormVertex :=
  (⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩)

private def b62IncidenceWeight (order : AxisOrder3) : Int :=
  if kuhnPositive order then 1 else -1

private def b62IncidenceTetra (order : AxisOrder3) : B62NormTetra :=
  globalTetrahedronVertices (b62IncidenceCell, order)

private def b62IncidenceCoreHit (order : AxisOrder3) : Bool :=
  let t := b62IncidenceTetra order
  decide (b62IncidenceCore = t.1 ∨ b62IncidenceCore = t.2.1 ∨
    b62IncidenceCore = t.2.2.1 ∨ b62IncidenceCore = t.2.2.2)

private def b62IncidencePuncturedChain : IntegerChain B62NormTetra :=
  ⟨[(b62IncidenceWeight .xzy, b62IncidenceTetra .xzy),
    (b62IncidenceWeight .yzx, b62IncidenceTetra .yzx),
    (b62IncidenceWeight .zxy, b62IncidenceTetra .zxy),
    (b62IncidenceWeight .zyx, b62IncidenceTetra .zyx)]⟩

private def b62IncidencePairBoundary
    (order partner : AxisOrder3) : IntegerChain B62NormTriangle :=
  b62NormalizeTriangleChain
    (boundary3
      (b62NormalizeTetrahedronChain
        ⟨[(b62IncidenceWeight order, b62IncidenceTetra order),
          (b62IncidenceWeight partner, b62IncidenceTetra partner)]⟩))

private def b62IncidenceMiddleFace (order : AxisOrder3) (upper : Bool) :
    B62NormTriangle :=
  let f := tetraMiddleFace b62IncidenceCell order upper
  (f.a, f.b, f.c)

/-- Which of the three post-puncture incidence classes a B4 internal face has. -/
inductive B62CellInternalFaceClass where
  | retainedInterior
  | punctureBoundary
  | removedStar
  deriving DecidableEq, Repr

def b62CellInternalFaceClassify (order : AxisOrder3) (upper : Bool) :
    B62CellInternalFaceClass :=
  let partner := (internalFacePartner order upper).1
  if b62IncidenceCoreHit order then
    if b62IncidenceCoreHit partner then .removedStar else .punctureBoundary
  else if b62IncidenceCoreHit partner then .punctureBoundary
  else .retainedInterior

/-- Whether a tagged external square triangle belongs to a retained tetrahedron. -/
def b62CellOuterFaceRetained (axis : Axis3) (upper half : Bool) : Bool :=
  !(b62IncidenceCoreHit (boundaryFaceTag axis upper half).1)

private def b62IncidenceOuterFace (axis : Axis3) (upper half : Bool) :
    B62NormTriangle :=
  let f := liftLocalFace b62IncidenceCell (boundaryFaceLocal axis upper half)
  (f.a, f.b, f.c)

private def b62IncidenceOuterCoefficient (axis : Axis3) (upper half : Bool) : Int :=
  let order := (boundaryFaceTag axis upper half).1
  chainCoefficient
    (b62NormalizeTriangleChain
      (boundary3
        (b62NormalizeTetrahedronChain
          ⟨[(b62IncidenceWeight order, b62IncidenceTetra order)]⟩)))
    (b62SortTriangle (b62IncidenceOuterFace axis upper half))

/-- In the selected cube exactly `.xyz` and `.yxz` meet the removed vertex. -/
theorem b62_selected_cube_core_hit_table :
    b62IncidenceCoreHit .xyz = true ∧
    b62IncidenceCoreHit .xzy = false ∧
    b62IncidenceCoreHit .yxz = true ∧
    b62IncidenceCoreHit .yzx = false ∧
    b62IncidenceCoreHit .zxy = false ∧
    b62IncidenceCoreHit .zyx = false := by
  decide

/-- Full twelve-row table: six internal geometric face pairs, each seen from
both incident tetrahedra, partition into 3 retained, 2 puncture, and 1 removed
star face. -/
theorem b62_selected_cube_internal_face_incidence_table :
    b62CellInternalFaceClassify .xyz false = .removedStar ∧
    b62CellInternalFaceClassify .xyz true = .punctureBoundary ∧
    b62CellInternalFaceClassify .xzy false = .retainedInterior ∧
    b62CellInternalFaceClassify .xzy true = .punctureBoundary ∧
    b62CellInternalFaceClassify .yxz false = .removedStar ∧
    b62CellInternalFaceClassify .yxz true = .punctureBoundary ∧
    b62CellInternalFaceClassify .yzx false = .retainedInterior ∧
    b62CellInternalFaceClassify .yzx true = .punctureBoundary ∧
    b62CellInternalFaceClassify .zxy false = .retainedInterior ∧
    b62CellInternalFaceClassify .zxy true = .retainedInterior ∧
    b62CellInternalFaceClassify .zyx false = .retainedInterior ∧
    b62CellInternalFaceClassify .zyx true = .retainedInterior := by
  decide

/-- B4 certifies each internal key has one partner, equal key, opposite
induced orientation, and no third tetrahedron in that cubical cell. -/
theorem b62_selected_cube_internal_pairing_certificate
    (order : AxisOrder3) (upper : Bool) :
    let partner := internalFacePartner order upper
    partner.1 ≠ order ∧
    middleFaceKey partner.1 partner.2 = middleFaceKey order upper ∧
    middleFaceOrientationSign partner.1 partner.2 =
      -middleFaceOrientationSign order upper ∧
    (∀ other otherUpper,
      middleFaceKey other otherUpper = middleFaceKey order upper →
        other = order ∨ other = partner.1) := by
  have hp := kuhn_internal_face_pairing order upper
  have hn := kuhn_internal_face_has_no_third order upper
  refine ⟨hp.1, hp.2.2.1, hp.2.2.2, ?_⟩
  intro other otherUpper hkey
  exact hn other otherUpper hkey

/-- The B6 normalization reproduces exact cancellation for each of the twelve
within-cell internal face incidences, not only for the three retained pairs. -/
theorem b62_selected_cube_internal_normalized_pair_cancellation
    (order : AxisOrder3) (upper : Bool) :
    let partner := (internalFacePartner order upper).1
    chainCoefficient
      (b62IncidencePairBoundary order partner)
      (b62SortTriangle (b62IncidenceMiddleFace order upper)) = 0 := by
  cases order <;> cases upper <;> decide

/-- Complete 12-tag external-face table: eight face triangles lie on retained
tetrahedra and four on tetrahedra removed with the core star. -/
theorem b62_selected_cube_outer_face_retention_table :
    b62CellOuterFaceRetained .x true false = false ∧
    b62CellOuterFaceRetained .x true true = true ∧
    b62CellOuterFaceRetained .x false false = true ∧
    b62CellOuterFaceRetained .x false true = true ∧
    b62CellOuterFaceRetained .y true false = false ∧
    b62CellOuterFaceRetained .y true true = true ∧
    b62CellOuterFaceRetained .y false false = true ∧
    b62CellOuterFaceRetained .y false true = true ∧
    b62CellOuterFaceRetained .z true false = true ∧
    b62CellOuterFaceRetained .z true true = true ∧
    b62CellOuterFaceRetained .z false false = false ∧
    b62CellOuterFaceRetained .z false true = false := by
  decide

/-- Every external-face entry's B6 normalized integer coefficient is exactly
B4's `boundaryFaceSign` for the same axis, side, and square half. -/
theorem b62_selected_cube_outer_face_sign_binding
    (axis : Axis3) (upper half : Bool) :
    b62IncidenceOuterCoefficient axis upper half =
      boundaryFaceSign axis upper half := by
  cases axis <;> cases upper <;> cases half <;> decide

/-- The punctured four-tetrahedron chain has two internal boundary faces next
to the removed core star; both survive with their exact signed coefficients. -/
theorem b62_selected_cube_puncture_boundary_faces :
    let tx := b62IncidenceTetra .xzy
    let ty := b62IncidenceTetra .yzx
    chainCoefficient
      (b62NormalizeTriangleChain
        (boundary3
          (b62NormalizeTetrahedronChain b62IncidencePuncturedChain)))
      (b62SortTriangle (tx.2.1, tx.1, tx.2.2.2)) = -1 ∧
    chainCoefficient
      (b62NormalizeTriangleChain
        (boundary3
          (b62NormalizeTetrahedronChain b62IncidencePuncturedChain)))
      (b62SortTriangle (ty.2.1, ty.1, ty.2.2.2)) = 1 := by
  constructor <;> decide

end Block6_1
