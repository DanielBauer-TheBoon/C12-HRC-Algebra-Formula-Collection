import Block6_1.NormalizedSupport

/-!
Concrete shared-face aggregation for two adjacent core-free Kuhn tetrahedra
in the frozen B4 3×3×3 triangulation. This is a local geometric witness,
not yet a theorem for every adjacent cell pair or a global subcomplex result.
-/

namespace Block6_1

open Block4_1
open GeometryGrammarV01

private def b62SharedCell : Block2_3.CubeCell 2 2 2 :=
  (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩)

private def b62SharedLeft : B62NormTetra :=
  globalTetrahedronVertices (b62SharedCell, .xzy)

private def b62SharedRight : B62NormTetra :=
  globalTetrahedronVertices (b62SharedCell, .zxy)

private def b62KuhnOrientationWeight (order : AxisOrder3) : Int :=
  if kuhnPositive order then 1 else -1

private def b62NormalizedKuhnPairBoundary
    (leftOrder rightOrder : AxisOrder3) : IntegerChain B62NormTriangle :=
  b62NormalizeTriangleChain
    (boundary3
      (b62NormalizeTetrahedronChain
        ⟨[(b62KuhnOrientationWeight leftOrder,
            globalTetrahedronVertices (b62SharedCell, leftOrder)),
          (b62KuhnOrientationWeight rightOrder,
            globalTetrahedronVertices (b62SharedCell, rightOrder))]⟩))

private def b62PuncturedSelectedCellChain : IntegerChain B62NormTetra :=
  ⟨[(b62KuhnOrientationWeight .xzy, b62SharedLeft),
    (b62KuhnOrientationWeight .yzx,
      globalTetrahedronVertices (b62SharedCell, .yzx)),
    (b62KuhnOrientationWeight .zxy, b62SharedRight),
    (b62KuhnOrientationWeight .zyx,
      globalTetrahedronVertices (b62SharedCell, .zyx))]⟩

theorem b62_shared_pair_orientation_weights :
    b62KuhnOrientationWeight .xzy = -1 ∧
    b62KuhnOrientationWeight .yzx = 1 ∧
    b62KuhnOrientationWeight .zxy = 1 ∧
    b62KuhnOrientationWeight .zyx = -1 := by
  simp [b62KuhnOrientationWeight, kuhnPositive]

/-- The two selected tetrahedra both avoid the punctured core. -/
theorem b62_shared_face_pair_core_free :
    b62RawCarrier3 b62SharedLeft ∧ b62RawCarrier3 b62SharedRight := by
  change
    b62RawCarrier3
        (globalTetrahedronVertices
          (b62SharedCell, AxisOrder3.xzy)) ∧
    b62RawCarrier3
        (globalTetrahedronVertices
          (b62SharedCell, AxisOrder3.zxy))
  simpa [b62SharedCell] using b62_adjacent_xzy_zxy_are_core_free

/-- The two core-free tetrahedra share the same ordered B4 boundary face
`(v₀,v₂,v₃)`, which is the fourth generator term with coefficient −1. -/
theorem b62_shared_face_raw_key_equal :
    (b62SharedLeft.1, b62SharedLeft.2.2.1, b62SharedLeft.2.2.2) =
      (b62SharedRight.1, b62SharedRight.2.2.1, b62SharedRight.2.2.2) := by
  decide

/-- A second shared raw face of two core-free tetrahedra is identical in the
frozen B4 boundary order. -/
theorem b62_shared_face_zxy_zyx_raw_key_equal :
    let left := globalTetrahedronVertices (b62SharedCell, .zxy)
    let right := globalTetrahedronVertices (b62SharedCell, .zyx)
    (left.2.1, left.1, left.2.2.2) =
      (right.2.1, right.1, right.2.2.2) := by
  decide

/-- The `.yzx` and `.zyx` core-free tetrahedra share their last B4 boundary
face with equal raw tuple order. -/
theorem b62_shared_face_yzx_zyx_raw_key_equal :
    let left := globalTetrahedronVertices (b62SharedCell, .yzx)
    let right := globalTetrahedronVertices (b62SharedCell, .zyx)
    (left.1, left.2.2.1, left.2.2.2) =
      (right.1, right.2.2.1, right.2.2.2) := by
  decide

/-- After applying the Kuhn orientation signs (`xzy` negative, `zxy`
positive), the coefficient of their common normalized face in the combined
B4 boundary is exactly zero. The statement includes the full B4 boundaries;
the result is obtained by exact integer aggregation and signed normalization.
-/
theorem b62_shared_face_boundary_cancels :
    chainCoefficient
      (b62NormalizedKuhnPairBoundary .xzy .zxy)
      (b62SortTriangle
        (b62SharedLeft.1, b62SharedLeft.2.2.1, b62SharedLeft.2.2.2)) = 0 := by
  decide

/-- The shared face of the other selected core-free neighbor pair also
aggregates to coefficient zero after applying B4's Kuhn orientation bits. -/
theorem b62_zxy_zyx_shared_face_boundary_cancels :
    let left := globalTetrahedronVertices (b62SharedCell, .zxy)
    chainCoefficient (b62NormalizedKuhnPairBoundary .zxy .zyx)
      (b62SortTriangle (left.2.1, left.1, left.2.2.2)) = 0 := by
  decide

/-- The `.yzx`/`.zyx` common internal face cancels coefficientwise as well. -/
theorem b62_yzx_zyx_shared_face_boundary_cancels :
    let left := globalTetrahedronVertices (b62SharedCell, .yzx)
    chainCoefficient (b62NormalizedKuhnPairBoundary .yzx .zyx)
      (b62SortTriangle (left.1, left.2.2.1, left.2.2.2)) = 0 := by
  decide

/-- The four core-free tetrahedra of the selected cube retain this face on the
boundary of the punctured local carrier: it is incident on the other side to a
tetrahedron containing the excluded core, so it must not be paired away. -/
theorem b62_puncture_star_face_remains_exposed :
    let face :=
      (b62SharedLeft.2.1, b62SharedLeft.1, b62SharedLeft.2.2.2)
    chainCoefficient
      (b62NormalizeTriangleChain
        (boundary3
          (b62NormalizeTetrahedronChain b62PuncturedSelectedCellChain)))
      (b62SortTriangle face) = -1 := by
  decide

end Block6_1
