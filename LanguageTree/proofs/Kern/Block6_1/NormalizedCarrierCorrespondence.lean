import Block6_1.PuncturedGridBoundary

set_option maxHeartbeats 0

namespace Block6_1

open Block4_1
open GeometryGrammarV01

private def b62CorrCore : B62GridVertex :=
  (⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩)

private def b62CorrCoreHit (t : B62GridTetrahedron) : Bool :=
  decide (b62CorrCore = t.1 ∨ b62CorrCore = t.2.1 ∨
    b62CorrCore = t.2.2.1 ∨ b62CorrCore = t.2.2.2)

/-- Canonical C³ keys obtained by normalizing the actual retained B4 Kuhn
tetrahedra, independently regenerated from B4's address enumeration. -/
def b62PuncturedB4CanonicalTetrahedronKeys : List B62GridTetrahedron :=
  (globalTetrahedronAddresses 2 2 2).filterMap fun address =>
    let tetrahedron := globalTetrahedronVertices address
    if b62CorrCoreHit tetrahedron then none
    else some (b62SortTetrahedron tetrahedron)

/-- Canonical C³ keys present in the normalized B6 finite chain. -/
def b62PuncturedNormalizedTetrahedronKeys : List B62GridTetrahedron :=
  ((b62NormalizeTetrahedronChain b62PuncturedGridTetrahedronChain).terms.map
    Prod.snd).eraseDups

/-- The normalized coefficient list has exactly the same canonical C³ key
support as the retained B4 address enumeration. This is a finite fixture
correspondence, not an arbitrary-chain quotient theorem. -/
theorem b62_punctured_C3_key_support_matches_B4 :
    b62PuncturedNormalizedTetrahedronKeys =
      b62PuncturedB4CanonicalTetrahedronKeys.eraseDups := by
  decide

theorem b62_punctured_B4_C3_key_count :
    b62PuncturedB4CanonicalTetrahedronKeys.eraseDups.length = 24 := by
  decide

theorem b62_punctured_normalized_C3_key_count :
    b62PuncturedNormalizedTetrahedronKeys.length = 24 := by
  decide

end Block6_1
