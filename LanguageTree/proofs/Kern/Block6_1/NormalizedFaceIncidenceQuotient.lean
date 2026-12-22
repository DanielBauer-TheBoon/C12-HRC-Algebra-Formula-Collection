import Block6_1.NormalizedFaceCarrierCorrespondence

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Block6_1

open Block4_1
open GeometryGrammarV01

/-- Every individual oriented B4 triangle-face incidence of the retained
tetrahedra, with the original tetrahedron weight and B4 boundary sign. -/
def b62PuncturedB4RawFaceIncidences : List (Int × B62GridTriangle) :=
  (boundary3 b62PuncturedGridTetrahedronChain).terms

/-- Apply B6's triangle normalization to each incidence separately. Equal
canonical keys remain as separate list entries so that shared-face quotient
classes and signed aggregation can be inspected. -/
def b62PuncturedB4CanonicalFaceIncidences : List (Int × B62GridTriangle) :=
  b62PuncturedB4RawFaceIncidences.bind fun incidence =>
    (b62NormalizeTriangleTerms incidence.2).map fun image =>
      (incidence.1 * image.1, image.2)

/-- Number of B4 face-incidence occurrences mapping to a canonical key. -/
def b62PuncturedFaceOccurrenceMultiplicity (face : B62GridTriangle) : Nat :=
  (b62PuncturedB4CanonicalFaceIncidences.filter
    fun incidence => incidence.2 == b62SortTriangle face).length

/-- The signed sum of the incidence occurrences in one canonical-key class. -/
def b62PuncturedFaceOccurrenceAggregate (face : B62GridTriangle) : Int :=
  b62PuncturedB4CanonicalFaceIncidences.foldl
    (fun acc incidence =>
      if incidence.2 = b62SortTriangle face then acc + incidence.1 else acc) 0

def b62PuncturedSingleIncidenceFaceKeys : List B62GridTriangle :=
  b62PuncturedNormalizedTriangleKeys.filter fun face =>
    b62PuncturedFaceOccurrenceMultiplicity face == 1

def b62PuncturedDoubleIncidenceFaceKeys : List B62GridTriangle :=
  b62PuncturedNormalizedTriangleKeys.filter fun face =>
    b62PuncturedFaceOccurrenceMultiplicity face == 2

def b62PuncturedFaceOccurrenceWeights (face : B62GridTriangle) : List Int :=
  (b62PuncturedB4CanonicalFaceIncidences.filter
    fun incidence => incidence.2 == b62SortTriangle face).map Prod.fst

def b62PuncturedFaceOccurrenceWeightSum (face : B62GridTriangle) : Int :=
  (b62PuncturedFaceOccurrenceWeights face).foldl (· + ·) 0

theorem b62_punctured_B4_raw_face_incidence_count :
    b62PuncturedB4RawFaceIncidences.length = 96 := by
  decide

theorem b62_punctured_B4_canonical_face_occurrence_count :
    b62PuncturedB4CanonicalFaceIncidences.length = 96 := by
  decide

theorem b62_punctured_B4_face_occurrence_key_support_matches_C2_carrier :
    (b62PuncturedB4CanonicalFaceIncidences.map Prod.snd).eraseDups =
      b62PuncturedNormalizedTriangleKeys := by
  decide

/-- `chainCoefficient` is exactly the signed fold over face occurrences in a
canonical-key equivalence class. -/
theorem b62_punctured_face_occurrence_aggregate_is_chain_coefficient
    (face : B62GridTriangle) :
    b62PuncturedFaceOccurrenceAggregate face =
      chainCoefficient ⟨b62PuncturedB4CanonicalFaceIncidences⟩
        (b62SortTriangle face) := by
  rfl

/-- The selected B6 boundary coefficient equals the B4 incidence-class sum
after quotienting each occurrence by the B6 canonical triangle key. -/
theorem b62_punctured_boundary_coefficient_is_face_class_aggregate
    (face : B62GridTriangle) :
    chainCoefficient b62PuncturedGridBoundary (b62SortTriangle face) =
      b62PuncturedFaceOccurrenceAggregate face := by
  change chainCoefficient
    (b62NormalizeTriangleChain
      (boundary3 (b62NormalizeTetrahedronChain b62PuncturedGridTetrahedronChain)))
    (b62SortTriangle face) = _
  rw [b62_normalize_tetrahedron_boundary_chain]
  rfl

theorem b62_punctured_each_face_key_has_one_or_two_incidences :
    b62PuncturedNormalizedTriangleKeys.all (fun face =>
      decide (b62PuncturedFaceOccurrenceMultiplicity face = 1 ∨
        b62PuncturedFaceOccurrenceMultiplicity face = 2)) = true := by
  decide

theorem b62_punctured_single_incidence_face_key_count :
    b62PuncturedSingleIncidenceFaceKeys.length = 48 := by
  decide

theorem b62_punctured_double_incidence_face_key_count :
    b62PuncturedDoubleIncidenceFaceKeys.length = 24 := by
  decide

theorem b62_punctured_double_incidence_faces_cancel_exactly :
    b62PuncturedDoubleIncidenceFaceKeys.all (fun face =>
      decide (b62PuncturedFaceOccurrenceAggregate face = 0)) = true := by
  decide

theorem b62_punctured_single_incidence_faces_have_unit_boundary_coefficient :
    b62PuncturedSingleIncidenceFaceKeys.all (fun face =>
      decide (b62PuncturedFaceOccurrenceAggregate face = 1 ∨
        b62PuncturedFaceOccurrenceAggregate face = -1)) = true := by
  decide

/-- Every twice-occurring face class consists of exactly two unit signed
incidences whose sum is zero; equivalently the two B4 orientations oppose. -/
theorem b62_punctured_double_incidence_faces_are_opposite_pairs :
    b62PuncturedDoubleIncidenceFaceKeys.all (fun face =>
      decide ((b62PuncturedFaceOccurrenceWeights face).length = 2) &&
      (b62PuncturedFaceOccurrenceWeights face).all (fun coeff =>
        coeff == 1 || coeff == -1) &&
      decide (b62PuncturedFaceOccurrenceWeightSum face = 0)) = true := by
  decide

end Block6_1
