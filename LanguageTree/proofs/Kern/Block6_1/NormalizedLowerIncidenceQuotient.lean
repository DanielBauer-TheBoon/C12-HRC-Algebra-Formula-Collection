import Block6_1.NormalizedFaceIncidenceQuotient

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Block6_1

open Block4_1
open GeometryGrammarV01

/-- B4's exact 2→1 boundary occurrences of the selected, normalized C²
boundary. Each oriented edge occurrence remains separate. -/
def b62PuncturedB4RawEdgeIncidences : List (Int × B62NormEdge) :=
  (boundary2 b62PuncturedGridBoundary).terms

/-- Canonicalize each B4 edge occurrence independently and preserve all
occurrences for signed aggregation by canonical edge key. -/
def b62PuncturedB4CanonicalEdgeIncidences : List (Int × B62NormEdge) :=
  b62PuncturedB4RawEdgeIncidences.bind fun incidence =>
    (b62NormalizeEdgeTerms incidence.2).map fun image =>
      (incidence.1 * image.1, image.2)

/-- Signed occurrence sum at one canonical C¹ edge key. -/
def b62PuncturedEdgeOccurrenceAggregate (edge : B62NormEdge) : Int :=
  b62PuncturedB4CanonicalEdgeIncidences.foldl
    (fun acc incidence =>
      if incidence.2 = edge then acc + incidence.1 else acc) 0

/-- Canonical C¹ edge keys in the occurrence-preserving descent. -/
def b62PuncturedB4CanonicalEdgeKeySupport : List B62NormEdge :=
  b62PuncturedB4CanonicalEdgeIncidences.map Prod.snd |>.eraseDups

/-- The coefficient of the B6-normalized C¹ boundary is exactly the signed
sum of the individually normalized B4 edge occurrences. -/
theorem b62_punctured_C1_occurrence_aggregate_is_normalized_boundary_coefficient
    (edge : B62NormEdge) :
    b62PuncturedEdgeOccurrenceAggregate edge =
      chainCoefficient
        (b62NormalizeEdgeChain (boundary2 b62PuncturedGridBoundary)) edge := by
  rfl

/-- The occurrence list's distinct keys are exactly the C¹ support emitted
by the normalized B6 boundary descent. -/
theorem b62_punctured_C1_occurrence_support_matches_normalized_descent :
    b62PuncturedB4CanonicalEdgeKeySupport =
      ((b62NormalizeEdgeChain (boundary2 b62PuncturedGridBoundary)).terms.map
        Prod.snd).eraseDups := by
  rfl

theorem b62_punctured_C1_raw_edge_occurrence_count :
    b62PuncturedB4RawEdgeIncidences.length = 288 := by
  decide

theorem b62_punctured_C1_canonical_edge_occurrence_count :
    b62PuncturedB4CanonicalEdgeIncidences.length = 288 := by
  decide

theorem b62_punctured_C1_canonical_key_count :
    b62PuncturedB4CanonicalEdgeKeySupport.length = 72 := by
  decide

/-- The selected C¹ descent commutes coefficientwise with B4's exact 2→1
boundary when the input triangle chain is passed through B6 normalization. -/
theorem b62_punctured_C1_normalization_commutes_with_B4_boundary
    (edge : B62NormEdge) :
    chainCoefficient
      (b62NormalizeEdgeChain (boundary2 b62PuncturedGridBoundary)) edge =
    chainCoefficient
      (b62NormalizeEdgeChain
        (boundary2
          (boundary3
            (b62NormalizeTetrahedronChain b62PuncturedGridTetrahedronChain))))
      edge := by
  exact b62_normalize_triangle_boundary_chain
    (boundary3 (b62NormalizeTetrahedronChain b62PuncturedGridTetrahedronChain)) edge

/-- Descend every canonical edge incidence by the frozen B4 1→0 boundary,
retaining separate signed vertex occurrences. -/
def b62PuncturedB4VertexIncidences : List (Int × B62NormVertex) :=
  b62PuncturedB4CanonicalEdgeIncidences.bind fun incidence =>
    (boundary1 ⟨[(incidence.1, incidence.2)]⟩).terms

/-- Signed incidence sum at one C⁰ vertex. -/
def b62PuncturedVertexOccurrenceAggregate (vertex : B62NormVertex) : Int :=
  b62PuncturedB4VertexIncidences.foldl
    (fun acc incidence =>
      if incidence.2 = vertex then acc + incidence.1 else acc) 0

/-- Distinct vertex keys in the occurrence-preserving C⁰ descent. -/
def b62PuncturedB4VertexKeySupport : List B62NormVertex :=
  b62PuncturedB4VertexIncidences.map Prod.snd |>.eraseDups

/-- The normalized B6 C⁰ coefficient equals the sum over individually
bounded canonical C¹ occurrences. -/
theorem b62_punctured_C0_occurrence_aggregate_is_boundary_coefficient
    (vertex : B62NormVertex) :
    b62PuncturedVertexOccurrenceAggregate vertex =
      chainCoefficient
        (boundary1 ⟨b62PuncturedB4CanonicalEdgeIncidences⟩) vertex := by
  rfl

/-- The occurrence key support exactly matches the C⁰ support after applying
the frozen B4 boundary to the normalized C¹ chain. -/
theorem b62_punctured_C0_occurrence_support_matches_normalized_descent :
    b62PuncturedB4VertexKeySupport =
      ((boundary1 ⟨b62PuncturedB4CanonicalEdgeIncidences⟩).terms.map
        Prod.snd).eraseDups := by
  rfl

theorem b62_punctured_C0_vertex_occurrence_count :
    b62PuncturedB4VertexIncidences.length = 576 := by
  decide

theorem b62_punctured_C0_vertex_key_count :
    b62PuncturedB4VertexKeySupport.length = 24 := by
  decide

/-- Explicit enumeration of all 27 vertices of the 3×3×3 vertex grid. -/
def b62PuncturedGridVertices : List B62NormVertex :=
  (finRangeCore 3).bind fun i =>
    (finRangeCore 3).bind fun j =>
      (finRangeCore 3).map fun k => (i, j, k)

theorem b62_punctured_grid_vertex_enumeration_count :
    b62PuncturedGridVertices.length = 27 := by
  decide

theorem b62_punctured_grid_vertex_enumeration_nodup :
    b62PuncturedGridVertices.Nodup := by
  decide

/-- On the complete finite vertex enumeration, the C⁰ coefficients obtained
after normalizing C² and C¹ equal those of the raw B4 boundary descent. -/
theorem b62_punctured_C0_normalization_commutes_with_B4_boundaries :
    b62PuncturedGridVertices.all (fun vertex =>
      decide (chainCoefficient
        (boundary1
          (b62NormalizeEdgeChain (boundary2 b62PuncturedGridBoundary))) vertex =
      chainCoefficient
        (boundary1
          (b62NormalizeEdgeChain
            (boundary2
              (boundary3
                (b62NormalizeTetrahedronChain b62PuncturedGridTetrahedronChain)))))
        vertex)) = true := by
  decide


end Block6_1
