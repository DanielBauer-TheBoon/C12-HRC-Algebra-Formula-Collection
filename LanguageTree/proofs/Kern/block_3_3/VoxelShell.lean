import Lean
import block_2_3.CubeInterface

namespace Block3_3

/-- SPECIFIED: origin-corner Chebyshev shells on the finite Block-2 cell grid.
The lower faces are the coordinate-zero faces; the shell index is the maximum
cell coordinate. The B2 open-boundary map treats cells outside the box as zero. -/
def shellIndex {m n p : Nat} (cell : Block2_3.CubeCell m n p) : Nat :=
  max cell.1.val (max cell.2.1.val cell.2.2.val)

/-- SPECIFIED: membership is exact equality with the unique computed shell index. -/
def inVoxelShell {m n p : Nat} (cell : Block2_3.CubeCell m n p) (k : Nat) : Prop :=
  shellIndex cell = k

/-- PROVED: every cell is covered by at least one shell index. -/
theorem shell_coverage {m n p : Nat} (cell : Block2_3.CubeCell m n p) :
    ∃ k, inVoxelShell cell k := ⟨shellIndex cell, rfl⟩

/-- PROVED: a cell belongs to at most one shell. -/
theorem shell_disjoint {m n p : Nat} (cell : Block2_3.CubeCell m n p)
    {a b : Nat} (ha : inVoxelShell cell a) (hb : inVoxelShell cell b) : a = b := by
  exact ha.symm.trans hb

/-- PROVED: each cell belongs to exactly one shell. -/
theorem shell_unique_partition {m n p : Nat} (cell : Block2_3.CubeCell m n p) :
    ∃ k, inVoxelShell cell k ∧ ∀ l, inVoxelShell cell l → l = k := by
  refine ⟨shellIndex cell, rfl, ?_⟩
  intro l hl
  exact hl.symm

/-- SPECIFIED: two cells are face-adjacent when exactly one coordinate changes
by one and the other two coordinates agree. -/
def faceAdjacent {m n p : Nat} (a b : Block2_3.CubeCell m n p) : Prop :=
  ((a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val) ∧
      a.2.1.val = b.2.1.val ∧ a.2.2.val = b.2.2.val) ∨
  ((a.2.1.val + 1 = b.2.1.val ∨ b.2.1.val + 1 = a.2.1.val) ∧
      a.1.val = b.1.val ∧ a.2.2.val = b.2.2.val) ∨
  ((a.2.2.val + 1 = b.2.2.val ∨ b.2.2.val + 1 = a.2.2.val) ∧
      a.1.val = b.1.val ∧ a.2.1.val = b.2.1.val)

/-- PROVED: componentwise successor bounds induce the same bound on the
coordinatewise maximum. -/
theorem max3_step (a₁ a₂ a₃ b₁ b₂ b₃ : Nat)
    (h₁ : a₁ ≤ b₁ + 1) (h₂ : a₂ ≤ b₂ + 1) (h₃ : a₃ ≤ b₃ + 1) :
    max a₁ (max a₂ a₃) ≤ max b₁ (max b₂ b₃) + 1 := by
  apply Nat.max_le.mpr
  constructor
  · exact Nat.le_trans h₁ (Nat.add_le_add_right (Nat.le_max_left b₁ (max b₂ b₃)) 1)
  · apply Nat.max_le.mpr
    constructor
    · exact Nat.le_trans h₂ (Nat.add_le_add_right
        (Nat.le_trans (Nat.le_max_left b₂ b₃) (Nat.le_max_right b₁ (max b₂ b₃))) 1)
    · exact Nat.le_trans h₃ (Nat.add_le_add_right
        (Nat.le_trans (Nat.le_max_right b₂ b₃) (Nat.le_max_right b₁ (max b₂ b₃))) 1)

/-- PROVED: face-adjacent cells have shell indices differing by at most one. -/
theorem faceAdjacent_shell_step {m n p : Nat} {a b : Block2_3.CubeCell m n p}
    (h : faceAdjacent a b) :
    shellIndex a ≤ shellIndex b + 1 ∧ shellIndex b ≤ shellIndex a + 1 := by
  rcases h with h | h | h
  · rcases h with ⟨hxy, hy, hz⟩
    rcases hxy with hxy | hxy
    · constructor
      · exact max3_step _ _ _ _ _ _ (by omega) (by omega) (by omega)
      · exact max3_step _ _ _ _ _ _ (by omega) (by omega) (by omega)
    · constructor
      · exact max3_step _ _ _ _ _ _ (by omega) (by omega) (by omega)
      · exact max3_step _ _ _ _ _ _ (by omega) (by omega) (by omega)
  · rcases h with ⟨hxy, hx, hz⟩
    rcases hxy with hxy | hxy
    · constructor
      · exact max3_step _ _ _ _ _ _ (by omega) (by omega) (by omega)
      · exact max3_step _ _ _ _ _ _ (by omega) (by omega) (by omega)
    · constructor
      · exact max3_step _ _ _ _ _ _ (by omega) (by omega) (by omega)
      · exact max3_step _ _ _ _ _ _ (by omega) (by omega) (by omega)
  · rcases h with ⟨hxy, hx, hy⟩
    rcases hxy with hxy | hxy
    · constructor
      · exact max3_step _ _ _ _ _ _ (by omega) (by omega) (by omega)
      · exact max3_step _ _ _ _ _ _ (by omega) (by omega) (by omega)
    · constructor
      · exact max3_step _ _ _ _ _ _ (by omega) (by omega) (by omega)
      · exact max3_step _ _ _ _ _ _ (by omega) (by omega) (by omega)

/-- SPECIFIED: the integer indicator chain of one voxel shell. -/
def shellIndicator (m n p k : Nat) : Block2_3.VolumeChain3 m n p := fun cell =>
  if shellIndex cell = k then 1 else 0

/-- SPECIFIED: the shell's oriented face boundary uses the named Block-2 `CubeFace`
carrier and `boundary3` map, including its zero-extension at the outer boundary. -/
def shellBoundary (m n p k : Nat) : Block2_3.SurfaceChain3 m n p :=
  Block2_3.boundary3 (shellIndicator m n p k)

/-- PROVED: shell boundary values are exactly the Block-2 oriented `boundary3`
of the declared integer shell-indicator volume chain. -/
theorem shellBoundary_is_boundary3 (m n p k : Nat) :
    shellBoundary m n p k = Block2_3.boundary3 (shellIndicator m n p k) := rfl

/-- PROVED: the origin-corner convention yields three distinct shells in a
nontrivial `3 × 3 × 3` cell carrier. -/
theorem cube3_shell_examples :
    shellIndex ((0 : Fin 3), (0 : Fin 3), (0 : Fin 3)) = 0 ∧
    shellIndex ((1 : Fin 3), (1 : Fin 3), (1 : Fin 3)) = 1 ∧
    shellIndex ((2 : Fin 3), (1 : Fin 3), (2 : Fin 3)) = 2 := by
  decide

/-- PROVED: at the lower x boundary, the shell-zero indicator has the negative
orientation prescribed by `boundary3`; at its first interior interface the
same face map returns the positive indicator difference. -/
theorem cube3_shell_boundary_check :
    shellBoundary 3 3 3 0 (Sum.inl ((0 : Fin 4), (0 : Fin 3), (0 : Fin 3))) = -1 ∧
    shellBoundary 3 3 3 0 (Sum.inl ((1 : Fin 4), (0 : Fin 3), (0 : Fin 3))) = 1 := by
  decide

/-- PROVED: if any extent is zero, the finite voxel carrier is empty. -/
theorem no_cells_of_zero_extent {m n p : Nat} (h : m = 0 ∨ n = 0 ∨ p = 0)
    (cell : Block2_3.CubeCell m n p) : False := by
  rcases cell with ⟨i, j, k⟩
  rcases h with hm | hn | hp
  · subst m
    exact Fin.elim0 i
  · subst n
    exact Fin.elim0 j
  · subst p
    exact Fin.elim0 k

/-- PROVED: the degenerate `0 × 2 × 2` grid has no cells; coverage and unique
shell assignment therefore have no exceptional boundary case. -/
theorem null_grid_check : ∀ cell : Block2_3.CubeCell 0 2 2, False := by
  intro cell
  exact Fin.elim0 cell.1

/-- PROVED: the oriented Block-2 boundary of a shell chain on the degenerate
`0 × 2 × 2` grid vanishes on every available `CubeFace`. -/
theorem null_grid_boundary_check : shellBoundary 0 2 2 0 = fun _ => 0 := by
  funext face
  cases face with
  | inl f =>
      rcases f with ⟨x, y, z⟩
      have hx : x = 0 := Fin.ext (by omega)
      subst x
      have hycases : y.val = 0 ∨ y.val = 1 := by omega
      have hzcases : z.val = 0 ∨ z.val = 1 := by omega
      rcases hycases with hy | hy
      · rcases hzcases with hz | hz
        · have hy' : y = (0 : Fin 2) := Fin.ext hy
          have hz' : z = (0 : Fin 2) := Fin.ext hz
          rw [hy', hz']
          decide
        · have hy' : y = (0 : Fin 2) := Fin.ext hy
          have hz' : z = (1 : Fin 2) := Fin.ext hz
          rw [hy', hz']
          decide
      · rcases hzcases with hz | hz
        · have hy' : y = (1 : Fin 2) := Fin.ext hy
          have hz' : z = (0 : Fin 2) := Fin.ext hz
          rw [hy', hz']
          decide
        · have hy' : y = (1 : Fin 2) := Fin.ext hy
          have hz' : z = (1 : Fin 2) := Fin.ext hz
          rw [hy', hz']
          decide
  | inr face =>
      cases face with
      | inl f => rcases f with ⟨x, y, z⟩; exact Fin.elim0 x
      | inr f => rcases f with ⟨x, y, z⟩; exact Fin.elim0 x

end Block3_3
