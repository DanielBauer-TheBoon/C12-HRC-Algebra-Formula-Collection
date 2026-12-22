import Block6_1.HodgeRuptureContract

/-!
Lean certificate for the exact 3×3×3 B6.2 sparse shell/cycle fixture.
The geometric support is encoded as selected ordered pairs on B4's full C¹
carrier; this file does not assert that the full tuple carrier is the Kuhn
triangulation or a cubical chain complex.
-/

namespace Block6_1

open Block4_1
open GeometryGrammarV01

abbrev B62Vertex := GridVertex3 2 2 2
abbrev B62Edge := EdgeSimplex3 2 2 2

private def v (x y z : Fin 3) : B62Vertex := (x, y, z)

private def v010 : B62Vertex := v ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩
private def left : B62Vertex := v ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩
private def v102 : B62Vertex := v ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩
private def top : B62Vertex := v ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
private def v210 : B62Vertex := v ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩
private def right : B62Vertex := v ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩
private def v122 : B62Vertex := v ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩
private def bottom : B62Vertex := v ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩
private def upperLeft : B62Vertex := v ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
private def upperRight : B62Vertex := v ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
private def lowerRight : B62Vertex := v ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩
private def lowerLeft : B62Vertex := v ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩
private def aboveCore : B62Vertex := v ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
private def b62KuhnCell : Block2_3.CubeCell 2 2 2 :=
  (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩)

/-- Four radial transfers: 1/2, 1/3, 3/4, and 5/6. The common positive
denominator 12 gives integer numerators 6, 4, 9, and 10. The oriented link
cycle carries 2/3 on each of its eight ordered edges (numerator 8). -/
def b62GeometricShellFlow : QFracCochainOn B62Edge :=
  ⟨⟨12, by decide⟩, fun e =>
    if e = (v010, left) then 6 else
    if e = (v102, top) then 4 else
    if e = (v210, right) then 9 else
    if e = (v122, bottom) then 10 else
    if e = (upperLeft, top) then 8 else
    if e = (top, upperRight) then 8 else
    if e = (upperRight, right) then 8 else
    if e = (right, lowerRight) then 8 else
    if e = (lowerRight, bottom) then 8 else
    if e = (bottom, lowerLeft) then 8 else
    if e = (lowerLeft, left) then 8 else
    if e = (left, upperLeft) then 8 else 0⟩

private def arrestBoundaryGradStarNumerator : Int :=
  (GradStar b62GeometricShellFlow).numerator left +
  (GradStar b62GeometricShellFlow).numerator top +
  (GradStar b62GeometricShellFlow).numerator right +
  (GradStar b62GeometricShellFlow).numerator bottom +
  (GradStar b62GeometricShellFlow).numerator
    (v ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩) +
  (GradStar b62GeometricShellFlow).numerator
    (v ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩)

/-- The marked six-vertex arrest boundary has exact net incoming numerator 29. -/
theorem b62_arrest_boundary_numerator :
    arrestBoundaryGradStarNumerator = 29 := by
  unfold arrestBoundaryGradStarNumerator b62GeometricShellFlow
    GradStar sumVertexInt sumFinInt
  decide

/-- The four radial entries have exact common-denominator numerator 29. -/
theorem b62_radial_total_numerator : (6 : Int) + 4 + 9 + 10 = 29 := by
  decide

/-- The boundary balance is exactly 29/12 = 29/12 in B4's QFrac encoding. -/
theorem b62_arrest_boundary_balance :
    Block5_1.qfracValueEq
      (⟨arrestBoundaryGradStarNumerator, ⟨12, by decide⟩⟩ : QFrac)
      (⟨29, ⟨12, by decide⟩⟩ : QFrac) := by
  rw [b62_arrest_boundary_numerator]
  rfl

/-- The oriented eight-edge link cycle has exact total 64/12 = 16/3. -/
theorem b62_cycle_circulation_numerator :
    b62GeometricShellFlow.numerator (upperLeft, top) +
    b62GeometricShellFlow.numerator (top, upperRight) +
    b62GeometricShellFlow.numerator (upperRight, right) +
    b62GeometricShellFlow.numerator (right, lowerRight) +
    b62GeometricShellFlow.numerator (lowerRight, bottom) +
    b62GeometricShellFlow.numerator (bottom, lowerLeft) +
    b62GeometricShellFlow.numerator (lowerLeft, left) +
    b62GeometricShellFlow.numerator (left, upperLeft) = 64 := by
  unfold b62GeometricShellFlow
  decide

/-- B4's signed global `GradStar` sum still cancels on all 27 vertices. -/
theorem b62_global_gradStar_sum_zero :
    sumVertexInt (fun x => (GradStar b62GeometricShellFlow).numerator x) = 0 :=
  GradStar_total_zero b62GeometricShellFlow

/-- The former 4/3 witness was a valid full-tuple address but is not a face of
the frozen Kuhn subdivision. Retain its exact value under an explicit name so
the geometric face result cannot be conflated with it. -/
theorem b62_nonKuhn_tuple_rot_numerator :
    (Rot b62GeometricShellFlow).numerator (left, upperLeft, top) = 16 := by
  unfold b62GeometricShellFlow Rot coboundary1
  decide

/-- This ordered triangle is the actual middle face of the B4.xyz Kuhn
tetrahedron in cell (0,0,1); it omits the punctured core vertex. -/
theorem b62_selected_triangle_is_kuhn_face :
    (tetraMiddleFace b62KuhnCell .xyz true).a = upperLeft ∧
    (tetraMiddleFace b62KuhnCell .xyz true).b = top ∧
    (tetraMiddleFace b62KuhnCell .xyz true).c = aboveCore := by
  simp [tetraMiddleFace, b62KuhnCell, upperLeft, top, aboveCore, v,
    cubeCorner, kuhnTetrahedron]

/-- The actual selected Kuhn face has exact curl 8/12 = 2/3 and is nonzero. -/
theorem b62_rot_witness_numerator :
    (Rot b62GeometricShellFlow).numerator (upperLeft, top, aboveCore) = 8 := by
  unfold b62GeometricShellFlow Rot coboundary1
  decide

theorem b62_rot_witness_nonzero :
    (Rot b62GeometricShellFlow).numerator (upperLeft, top, aboveCore) ≠ 0 := by
  rw [b62_rot_witness_numerator]
  decide

/-! ### Geometric support binding

The cochain is still represented on B4's full ordered-pair carrier.  The
following finite certificate checks that every edge in its explicit support
occurs as an unoriented edge of at least one frozen B4 Kuhn tetrahedron.  This
binds the sparse support to the triangulation; it is not yet a chain map for
arbitrary geometric chains.
-/

private def b62SupportEdges : List B62Edge :=
  [(v010, left), (v102, top), (v210, right), (v122, bottom),
   (upperLeft, top), (top, upperRight), (upperRight, right),
   (right, lowerRight), (lowerRight, bottom), (bottom, lowerLeft),
   (lowerLeft, left), (left, upperLeft)]

private def b62Cell (x y z : Fin 2) : Block2_3.CubeCell 2 2 2 := (x, y, z)

private def b62Core : B62Vertex := v ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩

private def b62TetrahedronAvoidsCore (t : OrientedTetrahedron3 2 2 2) : Prop :=
  t.v0 ≠ b62Core ∧ t.v1 ≠ b62Core ∧ t.v2 ≠ b62Core ∧ t.v3 ≠ b62Core

private def b62TetraVertexMem (x : B62Vertex) (t : OrientedTetrahedron3 2 2 2) : Prop :=
  x = t.v0 ∨ x = t.v1 ∨ x = t.v2 ∨ x = t.v3

/-- Raw ordered-tuple support generated by one core-free B4 Kuhn tetrahedron.
This retains B4's full tuple representation; degeneracies and shared-face
identification are intentionally left for the later normalization layer. -/
def b62CoreFreeTupleSupport (vertices : List B62Vertex) : Prop :=
  ∃ cell : Block2_3.CubeCell 2 2 2, ∃ order : AxisOrder3,
    b62TetrahedronAvoidsCore (kuhnTetrahedron cell order) ∧
    ∀ x, x ∈ vertices → b62TetraVertexMem x (kuhnTetrahedron cell order)

def b62RawCarrier0 (x : B62Vertex) : Prop :=
  b62CoreFreeTupleSupport [x]

def b62RawCarrier1 (e : B62Edge) : Prop :=
  b62CoreFreeTupleSupport [e.1, e.2]

def b62RawCarrier2 (t : TriangleSimplex3 2 2 2) : Prop :=
  b62CoreFreeTupleSupport [t.1, t.2.1, t.2.2]

def b62RawCarrier3 (t : TetraSimplex3 2 2 2) : Prop :=
  ∃ cell : Block2_3.CubeCell 2 2 2, ∃ order : AxisOrder3,
    b62TetrahedronAvoidsCore (kuhnTetrahedron cell order) ∧
    t = globalTetrahedronVertices (cell, order)

private theorem b62CoreFreeTupleSupport_mono {small large : List B62Vertex}
    (hlarge : b62CoreFreeTupleSupport large)
    (hsub : ∀ x, x ∈ small → x ∈ large) :
    b62CoreFreeTupleSupport small := by
  rcases hlarge with ⟨cell, order, hfree, hvertices⟩
  exact ⟨cell, order, hfree, fun x hx => hvertices x (hsub x hx)⟩

/-- The B4 boundary of a raw-carrier edge remains in its vertex carrier. -/
theorem b62_raw_edge_boundary_closed (e : B62Edge) (he : b62RawCarrier1 e) :
    b62RawCarrier0 e.1 ∧ b62RawCarrier0 e.2 := by
  constructor
  · exact b62CoreFreeTupleSupport_mono he (by
      intro x hx
      simp only [List.mem_singleton] at hx
      subst x
      simp)
  · exact b62CoreFreeTupleSupport_mono he (by
      intro x hx
      simp only [List.mem_singleton] at hx
      subst x
      simp)

/-- Every oriented B4 boundary edge of a raw-carrier triangle stays in that
carrier. This is support closure, before duplicate-face normalization. -/
theorem b62_raw_triangle_boundary_closed (t : TriangleSimplex3 2 2 2)
    (ht : b62RawCarrier2 t) :
    b62RawCarrier1 (t.2.1, t.2.2) ∧
    b62RawCarrier1 (t.1, t.2.2) ∧
    b62RawCarrier1 (t.1, t.2.1) := by
  refine ⟨?_, ?_, ?_⟩
  · exact b62CoreFreeTupleSupport_mono ht (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx ⊢
      rcases hx with h | h
      · subst x
        exact Or.inr (Or.inl rfl)
      · subst x
        exact Or.inr (Or.inr rfl))
  · exact b62CoreFreeTupleSupport_mono ht (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx ⊢
      rcases hx with h | h
      · subst x
        exact Or.inl rfl
      · subst x
        exact Or.inr (Or.inr rfl))
  · exact b62CoreFreeTupleSupport_mono ht (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx ⊢
      rcases hx with h | h
      · subst x
        exact Or.inl rfl
      · subst x
        exact Or.inr (Or.inl rfl))

/-- Every oriented B4 triangular face of a core-free tetrahedron remains in
the raw carrier generated by the same tetrahedron. -/
theorem b62_raw_tetrahedron_boundary_closed (t : TetraSimplex3 2 2 2)
    (ht : b62RawCarrier3 t) :
    b62RawCarrier2 (t.2.1, t.2.2.1, t.2.2.2) ∧
    b62RawCarrier2 (t.2.1, t.1, t.2.2.2) ∧
    b62RawCarrier2 (t.2.1, t.1, t.2.2.1) ∧
    b62RawCarrier2 (t.1, t.2.2.1, t.2.2.2) := by
  rcases ht with ⟨cell, order, hfree, htEq⟩
  subst t
  let u := kuhnTetrahedron cell order
  have hfull : b62CoreFreeTupleSupport [u.v0, u.v1, u.v2, u.v3] := by
    refine ⟨cell, order, hfree, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with h | h | h | h
    · subst x
      simp [b62TetraVertexMem, u]
    · subst x
      simp [b62TetraVertexMem, u]
    · subst x
      simp [b62TetraVertexMem, u]
    · subst x
      simp [b62TetraVertexMem, u]
  constructor
  · apply b62CoreFreeTupleSupport_mono hfull
    intro x hx
    dsimp [globalTetrahedronVertices, u] at hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx ⊢
    rcases hx with h | h | h
    · subst x; exact Or.inr (Or.inl rfl)
    · subst x; exact Or.inr (Or.inr (Or.inl rfl))
    · subst x; exact Or.inr (Or.inr (Or.inr rfl))
  constructor
  · apply b62CoreFreeTupleSupport_mono hfull
    intro x hx
    dsimp [globalTetrahedronVertices, u] at hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx ⊢
    rcases hx with h | h | h
    · subst x; exact Or.inr (Or.inl rfl)
    · subst x; exact Or.inl rfl
    · subst x; exact Or.inr (Or.inr (Or.inr rfl))
  constructor
  · apply b62CoreFreeTupleSupport_mono hfull
    intro x hx
    dsimp [globalTetrahedronVertices, u] at hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx ⊢
    rcases hx with h | h | h
    · subst x; exact Or.inr (Or.inl rfl)
    · subst x; exact Or.inl rfl
    · subst x; exact Or.inr (Or.inr (Or.inl rfl))
  · apply b62CoreFreeTupleSupport_mono hfull
    intro x hx
    dsimp [globalTetrahedronVertices, u] at hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx ⊢
    rcases hx with h | h | h
    · subst x; exact Or.inl rfl
    · subst x; exact Or.inr (Or.inr (Or.inl rfl))
    · subst x; exact Or.inr (Or.inr (Or.inr rfl))

private def b62EdgeOccursIn (e : B62Edge)
    (t : OrientedTetrahedron3 2 2 2) : Prop :=
  (e.1 = t.v0 ∧ e.2 = t.v1) ∨ (e.1 = t.v1 ∧ e.2 = t.v0) ∨
  (e.1 = t.v0 ∧ e.2 = t.v2) ∨ (e.1 = t.v2 ∧ e.2 = t.v0) ∨
  (e.1 = t.v0 ∧ e.2 = t.v3) ∨ (e.1 = t.v3 ∧ e.2 = t.v0) ∨
  (e.1 = t.v1 ∧ e.2 = t.v2) ∨ (e.1 = t.v2 ∧ e.2 = t.v1) ∨
  (e.1 = t.v1 ∧ e.2 = t.v3) ∨ (e.1 = t.v3 ∧ e.2 = t.v1) ∨
  (e.1 = t.v2 ∧ e.2 = t.v3) ∨ (e.1 = t.v3 ∧ e.2 = t.v2)

/-- Every edge in the twelve-edge sparse support occurs in some actual B4
Kuhn tetrahedron, with orientation ignored for incidence. -/
theorem b62_all_support_edges_are_kuhn_edges :
    ∀ e ∈ b62SupportEdges,
      ∃ cell : Block2_3.CubeCell 2 2 2, ∃ order : AxisOrder3,
        b62EdgeOccursIn e (kuhnTetrahedron cell order) := by
  intro e he
  simp only [b62SupportEdges, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h | h | h | h | h | h | h | h | h | h | h
  · subst e
    exact ⟨b62Cell ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩, .zxy, by
      simp [b62EdgeOccursIn, b62Cell, kuhnTetrahedron, cubeCorner, v, v010, left]
    ⟩
  · subst e
    exact ⟨b62Cell ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩, .zxy, by
      simp [b62EdgeOccursIn, b62Cell, kuhnTetrahedron, cubeCorner, v, v102, top]
    ⟩
  · subst e
    exact ⟨b62Cell ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩, .xzy, by
      simp [b62EdgeOccursIn, b62Cell, kuhnTetrahedron, cubeCorner, v, v210, right]
    ⟩
  · subst e
    exact ⟨b62Cell ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩, .yzx, by
      simp [b62EdgeOccursIn, b62Cell, kuhnTetrahedron, cubeCorner, v, v122, bottom]
    ⟩
  · subst e
    exact ⟨b62Cell ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩, .xyz, by
      simp [b62EdgeOccursIn, b62Cell, kuhnTetrahedron, cubeCorner, v, upperLeft, top]
    ⟩
  · subst e
    exact ⟨b62Cell ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩, .xyz, by
      simp [b62EdgeOccursIn, b62Cell, kuhnTetrahedron, cubeCorner, v, top, upperRight]
    ⟩
  · subst e
    exact ⟨b62Cell ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩, .xyz, by
      simp [b62EdgeOccursIn, b62Cell, kuhnTetrahedron, cubeCorner, v, upperRight, right]
    ⟩
  · subst e
    exact ⟨b62Cell ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩, .xyz, by
      simp [b62EdgeOccursIn, b62Cell, kuhnTetrahedron, cubeCorner, v, right, lowerRight]
    ⟩
  · subst e
    exact ⟨b62Cell ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩, .yxz, by
      simp [b62EdgeOccursIn, b62Cell, kuhnTetrahedron, cubeCorner, v, lowerRight, bottom]
    ⟩
  · subst e
    exact ⟨b62Cell ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩, .yxz, by
      simp [b62EdgeOccursIn, b62Cell, kuhnTetrahedron, cubeCorner, v, bottom, lowerLeft]
    ⟩
  · subst e
    exact ⟨b62Cell ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩, .yzx, by
      simp [b62EdgeOccursIn, b62Cell, kuhnTetrahedron, cubeCorner, v, lowerLeft, left]
    ⟩
  · subst e
    exact ⟨b62Cell ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩, .yzx, by
      simp [b62EdgeOccursIn, b62Cell, kuhnTetrahedron, cubeCorner, v, left, upperLeft]
    ⟩

/-- Stronger punctured-carrier witness: every selected support edge occurs in a
Kuhn tetrahedron whose four vertices avoid the marked core. This is the finite
3×3×3 carrier with the core's incident tetrahedra deleted, at the edge level. -/
theorem b62_all_support_edges_in_punctured_carrier :
    ∀ e ∈ b62SupportEdges,
      ∃ cell : Block2_3.CubeCell 2 2 2, ∃ order : AxisOrder3,
        b62TetrahedronAvoidsCore (kuhnTetrahedron cell order) ∧
        b62EdgeOccursIn e (kuhnTetrahedron cell order) := by
  intro e he
  simp only [b62SupportEdges, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h | h | h | h | h | h | h | h | h | h | h
  · subst e
    exact ⟨b62Cell ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩, .zyx, by
      simp [b62TetrahedronAvoidsCore, b62EdgeOccursIn, b62Core, b62Cell,
        kuhnTetrahedron, cubeCorner, v, v010, left]
    ⟩
  · subst e
    exact ⟨b62Cell ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩, .xzy, by
      simp [b62TetrahedronAvoidsCore, b62EdgeOccursIn, b62Core, b62Cell,
        kuhnTetrahedron, cubeCorner, v, v102, top]
    ⟩
  · subst e
    exact ⟨b62Cell ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩, .xyz, by
      simp [b62TetrahedronAvoidsCore, b62EdgeOccursIn, b62Core, b62Cell,
        kuhnTetrahedron, cubeCorner, v, v210, right]
    ⟩
  · subst e
    exact ⟨b62Cell ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩, .yxz, by
      simp [b62TetrahedronAvoidsCore, b62EdgeOccursIn, b62Core, b62Cell,
        kuhnTetrahedron, cubeCorner, v, v122, bottom]
    ⟩
  · subst e
    exact ⟨b62Cell ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩, .xzy, by
      simp [b62TetrahedronAvoidsCore, b62EdgeOccursIn, b62Core, b62Cell,
        kuhnTetrahedron, cubeCorner, v, upperLeft, top]
    ⟩
  · subst e
    exact ⟨b62Cell ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩, .zxy, by
      simp [b62TetrahedronAvoidsCore, b62EdgeOccursIn, b62Core, b62Cell,
        kuhnTetrahedron, cubeCorner, v, top, upperRight]
    ⟩
  · subst e
    exact ⟨b62Cell ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩, .xzy, by
      simp [b62TetrahedronAvoidsCore, b62EdgeOccursIn, b62Core, b62Cell,
        kuhnTetrahedron, cubeCorner, v, upperRight, right]
    ⟩
  · subst e
    exact ⟨b62Cell ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩, .xzy, by
      simp [b62TetrahedronAvoidsCore, b62EdgeOccursIn, b62Core, b62Cell,
        kuhnTetrahedron, cubeCorner, v, right, lowerRight]
    ⟩
  · subst e
    exact ⟨b62Cell ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩, .yzx, by
      simp [b62TetrahedronAvoidsCore, b62EdgeOccursIn, b62Core, b62Cell,
        kuhnTetrahedron, cubeCorner, v, lowerRight, bottom]
    ⟩
  · subst e
    exact ⟨b62Cell ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩, .yzx, by
      simp [b62TetrahedronAvoidsCore, b62EdgeOccursIn, b62Core, b62Cell,
        kuhnTetrahedron, cubeCorner, v, bottom, lowerLeft]
    ⟩
  · subst e
    exact ⟨b62Cell ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩, .zyx, by
      simp [b62TetrahedronAvoidsCore, b62EdgeOccursIn, b62Core, b62Cell,
        kuhnTetrahedron, cubeCorner, v, lowerLeft, left]
    ⟩
  · subst e
    exact ⟨b62Cell ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩, .yzx, by
      simp [b62TetrahedronAvoidsCore, b62EdgeOccursIn, b62Core, b62Cell,
        kuhnTetrahedron, cubeCorner, v, left, upperLeft]
    ⟩

/-- The selected nonzero-curl face also has a coface entirely outside the
punctured core star: it is the upper middle face of the `.xzy` tetrahedron. -/
theorem b62_selected_face_has_core_free_coface :
    (tetraMiddleFace (b62Cell ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)
      .xzy true).a = upperLeft ∧
    (tetraMiddleFace (b62Cell ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)
      .xzy true).b = top ∧
    (tetraMiddleFace (b62Cell ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)
      .xzy true).c = aboveCore ∧
    b62TetrahedronAvoidsCore
      (kuhnTetrahedron (b62Cell ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩) .xzy) := by
  simp [tetraMiddleFace, b62TetrahedronAvoidsCore, b62Core, b62Cell,
    kuhnTetrahedron, cubeCorner, upperLeft, top, aboveCore, v]

/-- The adjacent `.xzy` and `.zxy` tetrahedra in the selected cube both avoid
the marked core. Their shared face is therefore an internal face of the
punctured carrier, rather than a face contributed by a core-containing cell. -/
theorem b62_adjacent_xzy_zxy_are_core_free :
    b62RawCarrier3
        (globalTetrahedronVertices
          (b62Cell ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩, .xzy)) ∧
    b62RawCarrier3
        (globalTetrahedronVertices
          (b62Cell ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩, .zxy)) := by
  constructor
  · refine ⟨b62Cell ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩, .xzy, ?_, rfl⟩
    simp [b62TetrahedronAvoidsCore, b62Core, b62Cell,
      kuhnTetrahedron, cubeCorner, v]
  · refine ⟨b62Cell ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩, .zxy, ?_, rfl⟩
    simp [b62TetrahedronAvoidsCore, b62Core, b62Cell,
      kuhnTetrahedron, cubeCorner, v]

/-- A second adjacent pair in the selected cube is also wholly core-free. -/
theorem b62_adjacent_yzx_zyx_are_core_free :
    b62RawCarrier3
        (globalTetrahedronVertices
          (b62Cell ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩, .yzx)) ∧
    b62RawCarrier3
        (globalTetrahedronVertices
          (b62Cell ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩, .zyx)) := by
  constructor
  · refine ⟨b62Cell ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩, .yzx, ?_, rfl⟩
    simp [b62TetrahedronAvoidsCore, b62Core, b62Cell,
      kuhnTetrahedron, cubeCorner, v]
  · refine ⟨b62Cell ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩, .zyx, ?_, rfl⟩
    simp [b62TetrahedronAvoidsCore, b62Core, b62Cell,
      kuhnTetrahedron, cubeCorner, v]

end Block6_1
