import Block6_1.NormalizedLowerIncidenceQuotient

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Block6_1

open Block4_1
open GeometryGrammarV01

/-- The selected C¹ chain obtained by descending the normalized B4 C³
boundary through frozen `boundary2` and B6 edge normalization. -/
def b62PuncturedNormalizedC1BoundaryOfC3 : IntegerChain B62NormEdge :=
  b62NormalizeEdgeChain (boundary2 b62PuncturedGridBoundary)

/-- The selected C⁰ chain obtained by descending the same C³ boundary through
frozen `boundary2`, edge normalization, and frozen `boundary1`. -/
def b62PuncturedNormalizedC0BoundaryOfC3 : IntegerChain B62NormVertex :=
  boundary1 b62PuncturedNormalizedC1BoundaryOfC3

/-- The exact C¹ boundary-of-boundary residual vanishes after aggregation at
every emitted canonical edge key. -/
theorem b62_punctured_C3_boundary_squared_zero_on_C1_keys :
    b62PuncturedB4CanonicalEdgeKeySupport.all (fun edge =>
      decide (chainCoefficient b62PuncturedNormalizedC1BoundaryOfC3 edge = 0)) =
        true := by
  decide

/-- The exact C⁰ residual of the selected C³→C²→C¹→C⁰ descent vanishes on
all emitted canonical vertex keys after occurrence aggregation. -/
theorem b62_punctured_C3_boundary_cubed_zero_on_C0_keys :
    b62PuncturedB4VertexKeySupport.all (fun vertex =>
      decide (chainCoefficient b62PuncturedNormalizedC0BoundaryOfC3 vertex = 0)) =
        true := by
  decide

/-- The selected C⁰ residual is zero on every vertex of the full 3×3×3
grid, including vertices absent from the emitted occurrence support. -/
theorem b62_punctured_C3_boundary_cubed_zero_on_all_grid_vertices :
    b62PuncturedGridVertices.all (fun vertex =>
      decide (chainCoefficient b62PuncturedNormalizedC0BoundaryOfC3 vertex = 0)) =
        true := by
  decide

/-- A compact finite contract bundling both boundary-of-boundary checks with
explicit C¹ and complete C⁰ carrier enumerations. -/
structure B62SelectedBoundaryOfBoundaryContract : Prop where
  c1Zero : b62PuncturedB4CanonicalEdgeKeySupport.all (fun edge =>
    decide (chainCoefficient b62PuncturedNormalizedC1BoundaryOfC3 edge = 0)) = true
  c0Zero : b62PuncturedGridVertices.all (fun vertex =>
    decide (chainCoefficient b62PuncturedNormalizedC0BoundaryOfC3 vertex = 0)) = true

theorem b62_punctured_selected_boundary_of_boundary_contract :
    B62SelectedBoundaryOfBoundaryContract := by
  exact ⟨b62_punctured_C3_boundary_squared_zero_on_C1_keys,
    b62_punctured_C3_boundary_cubed_zero_on_all_grid_vertices⟩

/-- The selected finite coefficient-descent contract from B4's C³ carrier
through B6's normalized C²/C¹/C⁰ occurrence maps. This packages support
coverage, signed coefficient aggregation, compatibility with both frozen
lower B4 boundaries, and the two boundary-of-boundary residual checks. It is
not a geometric-subcomplex isomorphism statement. -/
structure B62SelectedFiniteDescentContract : Prop where
  c3Support : b62PuncturedNormalizedTetrahedronKeys =
    b62PuncturedB4CanonicalTetrahedronKeys.eraseDups
  c2OccurrenceSupport :
    (b62PuncturedB4CanonicalFaceIncidences.map Prod.snd).eraseDups =
      b62PuncturedNormalizedTriangleKeys
  c2Aggregate : ∀ face : B62GridTriangle,
    chainCoefficient b62PuncturedGridBoundary (b62SortTriangle face) =
      b62PuncturedFaceOccurrenceAggregate face
  c1OccurrenceSupport : b62PuncturedB4CanonicalEdgeKeySupport =
    ((b62NormalizeEdgeChain (boundary2 b62PuncturedGridBoundary)).terms.map
      Prod.snd).eraseDups
  c1Aggregate : ∀ edge : B62NormEdge,
    b62PuncturedEdgeOccurrenceAggregate edge =
      chainCoefficient
        (b62NormalizeEdgeChain (boundary2 b62PuncturedGridBoundary)) edge
  c1BoundaryCompatibility : ∀ edge : B62NormEdge,
    chainCoefficient
      (b62NormalizeEdgeChain (boundary2 b62PuncturedGridBoundary)) edge =
    chainCoefficient
      (b62NormalizeEdgeChain
        (boundary2
          (boundary3
            (b62NormalizeTetrahedronChain b62PuncturedGridTetrahedronChain))))
      edge
  c0OccurrenceSupport : b62PuncturedB4VertexKeySupport =
    ((boundary1 ⟨b62PuncturedB4CanonicalEdgeIncidences⟩).terms.map
      Prod.snd).eraseDups
  c0Aggregate : ∀ vertex : B62NormVertex,
    b62PuncturedVertexOccurrenceAggregate vertex =
      chainCoefficient
        (boundary1 ⟨b62PuncturedB4CanonicalEdgeIncidences⟩) vertex
  c0BoundaryCompatibility : b62PuncturedGridVertices.all (fun vertex =>
    decide (chainCoefficient
      (boundary1
        (b62NormalizeEdgeChain (boundary2 b62PuncturedGridBoundary))) vertex =
    chainCoefficient
      (boundary1
        (b62NormalizeEdgeChain
          (boundary2
            (boundary3
              (b62NormalizeTetrahedronChain b62PuncturedGridTetrahedronChain)))))
      vertex)) = true
  c1BoundarySquaredZero : b62PuncturedB4CanonicalEdgeKeySupport.all (fun edge =>
    decide (chainCoefficient b62PuncturedNormalizedC1BoundaryOfC3 edge = 0)) = true
  c0BoundaryCubedZero : b62PuncturedGridVertices.all (fun vertex =>
    decide (chainCoefficient b62PuncturedNormalizedC0BoundaryOfC3 vertex = 0)) = true

theorem b62_punctured_selected_finite_descent_contract :
    B62SelectedFiniteDescentContract := by
  exact {
    c3Support := b62_punctured_C3_key_support_matches_B4
    c2OccurrenceSupport := b62_punctured_B4_face_occurrence_key_support_matches_C2_carrier
    c2Aggregate := b62_punctured_boundary_coefficient_is_face_class_aggregate
    c1OccurrenceSupport := b62_punctured_C1_occurrence_support_matches_normalized_descent
    c1Aggregate := b62_punctured_C1_occurrence_aggregate_is_normalized_boundary_coefficient
    c1BoundaryCompatibility := b62_punctured_C1_normalization_commutes_with_B4_boundary
    c0OccurrenceSupport := b62_punctured_C0_occurrence_support_matches_normalized_descent
    c0Aggregate := b62_punctured_C0_occurrence_aggregate_is_boundary_coefficient
    c0BoundaryCompatibility := b62_punctured_C0_normalization_commutes_with_B4_boundaries
    c1BoundarySquaredZero := b62_punctured_C3_boundary_squared_zero_on_C1_keys
    c0BoundaryCubedZero := b62_punctured_C3_boundary_cubed_zero_on_all_grid_vertices }

end Block6_1
