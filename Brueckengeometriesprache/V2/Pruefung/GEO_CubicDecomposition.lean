import GEO_Quadraltrix16Map

namespace GeometryGrammarV01

/-- Number of unit cells in an `n×n×n` discrete cube. -/
def cubeCellCount (n : Nat) : Nat := n ^ 3

/-- Number of unit square faces on the exterior boundary of an `n×n×n` cube. -/
def cubeExteriorFaceCount (n : Nat) : Nat := 6 * n ^ 2

/-- Number of cells in the outer shell, after removing the concentric inner
    cube with side length `n - 2`. -/
def cubeShellCellCount (n : Nat) : Nat :=
  cubeCellCount n - cubeCellCount (n - 2)

/-- Minimal one-cell cube. -/
theorem unitCubeCellCount : cubeCellCount 1 = 1 := by decide

/-- A single unit cube has six exterior unit-square faces. -/
theorem unitCubeExteriorFaceCount : cubeExteriorFaceCount 1 = 6 := by decide

/-- The 3×3×3 cube partitions into one central cell, six face-center cells,
    twelve edge-center cells, and eight corner cells. -/
theorem threeCubeCellPartition :
    cubeCellCount 3 = 1 + 6 + 12 + 8 := by decide

/-- Removing the central cell from a 3×3×3 cube leaves its 26-cell shell. -/
theorem threeCubeShellCount : cubeShellCellCount 3 = 26 := by decide

/-- Exterior faces contributed by the 3×3×3 boundary cell classes: each of
    six face centers contributes one, each of twelve edge centers contributes
    two, and each of eight corners contributes three. -/
theorem threeCubeBoundaryFacePartition :
    6 * 1 + 12 * 2 + 8 * 3 = cubeExteriorFaceCount 3 := by decide

/-- The three layers of a 3×3×3 cube each contain nine cells; the middle layer
    is the axial cut through the central cell. -/
theorem threeCubeAxialLayerPartition :
    cubeCellCount 3 = 9 + 9 + 9 := by decide

/-- A 4×4×4 cube partitions into its 2×2×2 interior and a 56-cell outer shell. -/
theorem fourCubeCellPartition :
    cubeCellCount 4 = cubeCellCount 2 + 56 := by decide

/-- The outer shell around the 2×2×2 core has 56 cells. -/
theorem fourCubeShellCount : cubeShellCellCount 4 = 56 := by decide

/-- Six 4×4 exterior faces contain 96 unit-square faces in total. -/
theorem fourCubeExteriorFaceCount : cubeExteriorFaceCount 4 = 96 := by decide

/-- Each axial half of a 4×4×4 cube contains two layers of 4×4 cells. -/
def fourCubePositiveAxialHalfCellCount : Nat := 2 * 4 * 4
def fourCubeNegativeAxialHalfCellCount : Nat := 2 * 4 * 4

/-- The two halves across any one of the three coordinate axes have equal cell
    counts, giving 32 positive and 32 negative contrast positions. -/
theorem fourCubeAxialHalfBalance :
    fourCubePositiveAxialHalfCellCount = fourCubeNegativeAxialHalfCellCount := by decide

/-- The signed axial cell-count contrast is exactly zero on the 4×4×4 cube. -/
theorem fourCubeAxialContrastZero :
    fourCubePositiveAxialHalfCellCount - fourCubeNegativeAxialHalfCellCount = 0 := by decide

end GeometryGrammarV01
