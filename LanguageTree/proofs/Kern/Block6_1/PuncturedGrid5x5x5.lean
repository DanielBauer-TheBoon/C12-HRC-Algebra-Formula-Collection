import Block6_1.SignedGeometricOrientation

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-!
5×5×5 vertex-grid punctured Kuhn fixture. This module deliberately uses
5×5×5-specific ordered B4 carriers and normalizers: it does not silently
reuse B6's 3×3×3 vertex code. The marked center vertex is (2,2,2), and every
B4 Kuhn tetrahedron incident to it is removed.
-/

namespace Block6_1

open Block4_1
open GeometryGrammarV01

abbrev B625Vertex := GridVertex3 4 4 4
abbrev B625Edge := EdgeSimplex3 4 4 4
abbrev B625Triangle := TriangleSimplex3 4 4 4
abbrev B625Tetrahedron := TetraSimplex3 4 4 4

def b625VertexCode (v : B625Vertex) : Nat :=
  v.1.val * 25 + v.2.1.val * 5 + v.2.2.val

theorem b625VertexCode_injective {a b : B625Vertex}
    (h : b625VertexCode a = b625VertexCode b) : a = b := by
  change a.1.val * 25 + a.2.1.val * 5 + a.2.2.val =
    b.1.val * 25 + b.2.1.val * 5 + b.2.2.val at h
  apply Prod.ext
  · apply Fin.ext
    omega
  · apply Prod.ext
    · apply Fin.ext
      omega
    · apply Fin.ext
      omega

def b625Core : B625Vertex :=
  (⟨2, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩)

def b625CoreHit (t : B625Tetrahedron) : Bool :=
  decide (b625Core = t.1 ∨ b625Core = t.2.1 ∨
    b625Core = t.2.2.1 ∨ b625Core = t.2.2.2)

def b625OrientationWeight (order : AxisOrder3) : Int :=
  if kuhnPositive order then 1 else -1

/-- Frozen B4 4×4×4 cell-address Kuhn carrier with the center vertex-star removed. -/
def b625PuncturedTetrahedronChain : IntegerChain B625Tetrahedron :=
  ⟨(globalTetrahedronAddresses 4 4 4).filterMap fun address =>
    let t := globalTetrahedronVertices address
    if b625CoreHit t then none else some (b625OrientationWeight address.2, t)⟩

/-- Five-vertex-code canonical orientation for a B4 edge. -/
def b625NormalizeEdgeTerms (e : B625Edge) : List (Int × B625Edge) :=
  if e.1 = e.2 then [] else
  if b625VertexCode e.1 < b625VertexCode e.2 then [(1, e)]
  else [(-1, (e.2, e.1))]

def b625NormalizeEdgeChain (c : IntegerChain B625Edge) : IntegerChain B625Edge :=
  ⟨c.terms.bind fun term =>
    (b625NormalizeEdgeTerms term.2).map fun image => (term.1 * image.1, image.2)⟩

/-- Three-key sorting network and its alternating orientation sign. -/
def b625SortTriangle (t : B625Triangle) : B625Triangle :=
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  if b625VertexCode a ≤ b625VertexCode b then
    if b625VertexCode b ≤ b625VertexCode c then (a, b, c)
    else if b625VertexCode a ≤ b625VertexCode c then (a, c, b)
    else (c, a, b)
  else
    if b625VertexCode a ≤ b625VertexCode c then (b, a, c)
    else if b625VertexCode b ≤ b625VertexCode c then (b, c, a)
    else (c, b, a)

def b625TriangleOrientation (t : B625Triangle) : Int :=
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  if a = b ∨ a = c ∨ b = c then 0 else
  if b625VertexCode a ≤ b625VertexCode b then
    if b625VertexCode b ≤ b625VertexCode c then 1
    else if b625VertexCode a ≤ b625VertexCode c then -1 else 1
  else
    if b625VertexCode a ≤ b625VertexCode c then -1
    else if b625VertexCode b ≤ b625VertexCode c then 1 else -1

def b625NormalizeTriangleTerms (t : B625Triangle) : List (Int × B625Triangle) :=
  if b625TriangleOrientation t = 0 then []
  else [(b625TriangleOrientation t, b625SortTriangle t)]

def b625NormalizeTriangleChain (c : IntegerChain B625Triangle) : IntegerChain B625Triangle :=
  ⟨c.terms.bind fun term =>
    (b625NormalizeTriangleTerms term.2).map fun image => (term.1 * image.1, image.2)⟩

/-- Five-comparator sorting network for a four-vertex tuple. -/
def b625CompareSwap (a b : B625Vertex) : (B625Vertex × B625Vertex) × Bool :=
  if b625VertexCode a ≤ b625VertexCode b then ((a,b), false) else ((b,a), true)

def b625SortTetrahedron (t : B625Tetrahedron) : B625Tetrahedron :=
  let ab := b625CompareSwap t.1 t.2.1
  let cd := b625CompareSwap t.2.2.1 t.2.2.2
  let ac := b625CompareSwap ab.1.1 cd.1.1
  let bd := b625CompareSwap ab.1.2 cd.1.2
  let bc := b625CompareSwap bd.1.1 ac.1.2
  (ac.1.1, bc.1.1, bc.1.2, bd.1.2)

def b625TetrahedronSortSign (t : B625Tetrahedron) : Int :=
  let ab := b625CompareSwap t.1 t.2.1
  let cd := b625CompareSwap t.2.2.1 t.2.2.2
  let ac := b625CompareSwap ab.1.1 cd.1.1
  let bd := b625CompareSwap ab.1.2 cd.1.2
  let bc := b625CompareSwap bd.1.1 ac.1.2
  (if ab.2 then -1 else 1) * (if cd.2 then -1 else 1) *
  (if ac.2 then -1 else 1) * (if bd.2 then -1 else 1) *
  (if bc.2 then -1 else 1)

def b625TetrahedronOrientation (t : B625Tetrahedron) : Int :=
  let a := t.1
  let b := t.2.1
  let c := t.2.2.1
  let d := t.2.2.2
  if a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d then 0
  else b625TetrahedronSortSign t

def b625NormalizeTetrahedronTerms (t : B625Tetrahedron) : List (Int × B625Tetrahedron) :=
  if b625TetrahedronOrientation t = 0 then []
  else [(b625TetrahedronOrientation t, b625SortTetrahedron t)]

def b625NormalizeTetrahedronChain (c : IntegerChain B625Tetrahedron) : IntegerChain B625Tetrahedron :=
  ⟨c.terms.bind fun term =>
    (b625NormalizeTetrahedronTerms term.2).map fun image => (term.1 * image.1, image.2)⟩

/-- Normalized selected chain descent through frozen B4 boundaries. -/
def b625PuncturedC3 : IntegerChain B625Tetrahedron :=
  b625NormalizeTetrahedronChain b625PuncturedTetrahedronChain

def b625PuncturedC2 : IntegerChain B625Triangle :=
  b625NormalizeTriangleChain (boundary3 b625PuncturedC3)

def b625PuncturedC1 : IntegerChain B625Edge :=
  b625NormalizeEdgeChain (boundary2 b625PuncturedC2)

def b625PuncturedC0 : IntegerChain B625Vertex := boundary1 b625PuncturedC1

/-- The selected retained tetrahedra are exactly the 5×5×5-grid Kuhn addresses
not incident to the central vertex. -/
theorem b625_punctured_raw_tetrahedron_count :
    b625PuncturedTetrahedronChain.terms.length = 360 := by decide

theorem b625_punctured_normalized_tetrahedron_count :
    b625PuncturedC3.terms.length = 360 := by decide

/-- Canonical unoriented vertex-code keys for the 5×5×5 carrier. -/
def b625GeoVertexKey (v : B625Vertex) : List Nat :=
  b62SortNatList [b625VertexCode v]

def b625GeoEdgeKey (e : B625Edge) : List Nat :=
  b62SortNatList [b625VertexCode e.1, b625VertexCode e.2]

def b625GeoTriangleKey (t : B625Triangle) : List Nat :=
  b62SortNatList [b625VertexCode t.1, b625VertexCode t.2.1, b625VertexCode t.2.2]

def b625GeoTetrahedronKey (t : B625Tetrahedron) : List Nat :=
  b62SortNatList [b625VertexCode t.1, b625VertexCode t.2.1,
    b625VertexCode t.2.2.1, b625VertexCode t.2.2.2]

/-- 5×5×5 normalized B4 chains transported into the canonical geometric basis. -/
def b625GeoC3 : IntegerChain (List Nat) :=
  ⟨b625PuncturedC3.terms.map fun term => (term.1, b625GeoTetrahedronKey term.2)⟩
def b625GeoC2 : IntegerChain (List Nat) :=
  ⟨b625PuncturedC2.terms.map fun term => (term.1, b625GeoTriangleKey term.2)⟩
def b625GeoC1 : IntegerChain (List Nat) :=
  ⟨b625PuncturedC1.terms.map fun term => (term.1, b625GeoEdgeKey term.2)⟩
def b625GeoC0 : IntegerChain (List Nat) :=
  ⟨b625PuncturedC0.terms.map fun term => (term.1, b625GeoVertexKey term.2)⟩

/-- Retained oriented B4 Kuhn tetrahedra belonging to one 4×4×4 cell. -/
def b625CellTetrahedra (cell : Block2_3.CubeCell 4 4 4) :
    IntegerChain B625Tetrahedron :=
  ⟨kuhnOrders.filterMap fun order =>
    let t := globalTetrahedronVertices (cell, order)
    if b625CoreHit t then none else some (b625OrientationWeight order, t)⟩

/-- A bounded address block, used to keep exact finite normalization checks
small enough for the Lean kernel's reduction budget. -/
def b625RawCellBlock (start : Nat) : IntegerChain B625Tetrahedron :=
  ⟨((cubeCellAddresses 4 4 4).drop start).take 1 |>.bind fun cell =>
    (b625CellTetrahedra cell).terms⟩

def b625NormalizedCellBlockC3 (start : Nat) : IntegerChain B625Tetrahedron :=
  b625NormalizeTetrahedronChain (b625RawCellBlock start)

def b625NormalizedCellBlockC2 (start : Nat) : IntegerChain B625Triangle :=
  b625NormalizeTriangleChain (boundary3 (b625NormalizedCellBlockC3 start))

def b625GeometricCellBlockC3 (start : Nat) : IntegerChain (List Nat) :=
  ⟨(b625NormalizedCellBlockC3 start).terms.map fun term =>
    (term.1, b625GeoTetrahedronKey term.2)⟩

def b625GeometricCellBlockC2 (start : Nat) : IntegerChain (List Nat) :=
  ⟨(b625NormalizedCellBlockC2 start).terms.map fun term =>
    (term.1, b625GeoTriangleKey term.2)⟩

def b625GeometricBlockCoefficientAgreement (left right : IntegerChain (List Nat)) : Bool :=
  let keys := (left.terms.map Prod.snd ++ right.terms.map Prod.snd).eraseDups
  keys.all fun key => decide (chainCoefficient left key = chainCoefficient right key)

def b625CellBlockC3BoundaryAgreement (start : Nat) : Bool :=
  b625GeometricBlockCoefficientAgreement
    (chainBoundary b62GeometricBoundary3 (b625GeometricCellBlockC3 start))
    (b625GeometricCellBlockC2 start)


def b625GeometricCoefficientAgreement (left right : IntegerChain (List Nat)) : Bool :=
  let keys := (left.terms.map Prod.snd ++ right.terms.map Prod.snd).eraseDups
  keys.all fun key => decide (chainCoefficient left key = chainCoefficient right key)

theorem b625_b4_global_tetrahedron_address_count :
    (globalTetrahedronAddresses 4 4 4).length = 384 := by decide

def b625CoreStarTetrahedronChain : IntegerChain B625Tetrahedron :=
  ⟨(globalTetrahedronAddresses 4 4 4).filterMap fun address =>
    let t := globalTetrahedronVertices address
    if b625CoreHit t then some (b625OrientationWeight address.2, t) else none⟩

theorem b625_core_star_removed_tetrahedron_count :
    b625CoreStarTetrahedronChain.terms.length = 24 := by decide

theorem b625_punctured_raw_tetrahedron_count_is_complement :
    b625CoreStarTetrahedronChain.terms.length +
      b625PuncturedTetrahedronChain.terms.length = 384 := by decide

end Block6_1
