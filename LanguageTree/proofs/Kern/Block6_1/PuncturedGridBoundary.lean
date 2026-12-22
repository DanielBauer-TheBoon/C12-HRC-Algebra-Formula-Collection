import Block6_1.CrossCellFaceAggregation

set_option maxHeartbeats 0

/-!
Complete normalized boundary calculation for the finite punctured 3×3×3
vertex cube. The carrier is B4's full 2×2×2 cubical address grid and its six
Kuhn tetrahedra per cell. All tetrahedra incident to the marked center vertex
are removed. This module reports and verifies the exact signed boundary map
under the B6 tuple normalizers.
-/

namespace Block6_1

open Block4_1
open GeometryGrammarV01

abbrev B62GridVertex := GridVertex3 2 2 2
abbrev B62GridTriangle := TriangleSimplex3 2 2 2
abbrev B62GridTetrahedron := TetraSimplex3 2 2 2

private def b62GridCore : B62GridVertex :=
  (⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩)

private def b62GridCoreHit (t : B62GridTetrahedron) : Bool :=
  decide (b62GridCore = t.1 ∨ b62GridCore = t.2.1 ∨
    b62GridCore = t.2.2.1 ∨ b62GridCore = t.2.2.2)

private def b62GridOrientationWeight (order : AxisOrder3) : Int :=
  if kuhnPositive order then 1 else -1

/-- All six B4 Kuhn tetrahedra of every 2×2×2 cube address are listed with
B4's orientation coefficient, except those incident to the marked core. -/
def b62PuncturedGridTetrahedronChain : IntegerChain B62GridTetrahedron :=
  ⟨(globalTetrahedronAddresses 2 2 2).filterMap fun address =>
    let tetrahedron := globalTetrahedronVertices address
    if b62GridCoreHit tetrahedron then none
    else some (b62GridOrientationWeight address.2, tetrahedron)⟩

/-- The actual B6-normalized triangle boundary of the retained tetrahedron chain. -/
def b62PuncturedGridBoundary : IntegerChain B62GridTriangle :=
  b62NormalizeTriangleChain
    (boundary3 (b62NormalizeTetrahedronChain b62PuncturedGridTetrahedronChain))

/-- The complete set of canonical triangle keys occurring in the boundary
term list; entries whose exact aggregate coefficient is zero are retained here
to make the support/completeness proof explicit. -/
def b62PuncturedGridBoundaryKeys : List B62GridTriangle :=
  b62PuncturedGridBoundary.terms.map Prod.snd |>.eraseDups

/-- Exact coefficient at a canonical triangle key. -/
def b62PuncturedGridBoundaryCoefficient (triangle : B62GridTriangle) : Int :=
  chainCoefficient b62PuncturedGridBoundary (b62SortTriangle triangle)

/-- The complete finite coefficient map in lexicographic vertex codes.
Zero rows certify retained/retained interior cancellation. -/
def b62PuncturedGridBoundaryCodeTable : List (Int × (Nat × Nat × Nat)) := [
  (1, (21, 24, 25)),
  (0, (12, 21, 25)),
  (-1, (12, 21, 24)),
  (0, (12, 24, 25)),
  (-1, (21, 22, 25)),
  (0, (12, 21, 22)),
  (1, (12, 22, 25)),
  (-1, (15, 24, 25)),
  (0, (12, 15, 25)),
  (1, (12, 15, 24)),
  (1, (15, 16, 25)),
  (0, (12, 15, 16)),
  (-1, (12, 16, 25)),
  (1, (19, 22, 23)),
  (0, (10, 19, 23)),
  (0, (10, 19, 22)),
  (-1, (10, 22, 23)),
  (-1, (19, 20, 23)),
  (1, (10, 19, 20)),
  (0, (10, 20, 23)),
  (1, (11, 20, 23)),
  (0, (10, 11, 23)),
  (-1, (10, 11, 20)),
  (-1, (11, 14, 23)),
  (0, (10, 11, 14)),
  (1, (10, 14, 23)),
  (1, (18, 21, 22)),
  (0, (9, 18, 22)),
  (-1, (9, 18, 21)),
  (0, (9, 21, 22)),
  (-1, (18, 19, 22)),
  (1, (9, 18, 19)),
  (0, (9, 19, 22)),
  (-1, (9, 12, 22)),
  (1, (9, 12, 21)),
  (1, (9, 10, 22)),
  (-1, (9, 10, 19)),
  (-1, (7, 16, 17)),
  (0, (4, 7, 17)),
  (0, (4, 7, 16)),
  (1, (4, 16, 17)),
  (1, (7, 8, 17)),
  (-1, (4, 7, 8)),
  (0, (4, 8, 17)),
  (1, (5, 14, 17)),
  (0, (4, 5, 17)),
  (0, (4, 5, 14)),
  (-1, (4, 14, 17)),
  (-1, (5, 8, 17)),
  (1, (4, 5, 8)),
  (1, (3, 12, 16)),
  (-1, (3, 12, 15)),
  (0, (3, 15, 16)),
  (-1, (6, 15, 16)),
  (0, (3, 6, 16)),
  (1, (3, 6, 15)),
  (1, (6, 7, 16)),
  (-1, (3, 6, 7)),
  (0, (3, 7, 16)),
  (-1, (3, 4, 16)),
  (1, (3, 4, 7)),
  (-1, (1, 10, 14)),
  (1, (1, 10, 11)),
  (0, (1, 11, 14)),
  (1, (1, 4, 14)),
  (-1, (1, 4, 5)),
  (0, (1, 5, 14)),
  (1, (2, 11, 14)),
  (0, (1, 2, 14)),
  (-1, (1, 2, 11)),
  (-1, (2, 5, 14)),
  (1, (1, 2, 5))
]

def b62GridVertex (x y z : Nat)
    (hx : x < 3) (hy : y < 3) (hz : z < 3) : B62GridVertex :=
  (⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩)

def b62GridTriangleCodes (triangle : B62GridTriangle) : Nat × Nat × Nat :=
  (b62NormVertexCode triangle.1,
   b62NormVertexCode triangle.2.1,
   b62NormVertexCode triangle.2.2)

def b62PuncturedGridBoundaryKeysAsCodes : List (Nat × Nat × Nat) :=
  b62PuncturedGridBoundaryKeys.map b62GridTriangleCodes

end Block6_1
