import Block6_1.NormalizedBoundaryOfBoundary

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-!
Independent finite set-valued carrier check for the selected punctured 3×3×3
fixture. The geometric-side lists are generated directly from retained B4
ordered tetrahedra, by enumerating their 4 vertices, 6 edges, and 4 triangular
faces. Each unordered simplex is represented by the sorted list of injective
B6 vertex codes. The tuple-normalized side is mapped separately. This proves a
finite setwise carrier comparison; it is not a topological realization or an
orientation-preserving chain-isomorphism theorem.
-/

namespace Block6_1

open Block4_1
open GeometryGrammarV01

/-- Insert a natural number into an already sorted list. -/
def b62InsertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: b62InsertNat x ys

/-- Structural insertion sort used to represent a finite unordered vertex set. -/
def b62SortNatList : List Nat → List Nat
  | [] => []
  | x :: xs => b62InsertNat x (b62SortNatList xs)

/-- The order-independent canonical vertex-code list of a tuple. -/
def b62GeometricVertexSetKey (vertices : List B62NormVertex) : List Nat :=
  b62SortNatList (vertices.map b62NormVertexCode)

def b62GeoEdgeKey (e : B62NormEdge) : List Nat :=
  b62GeometricVertexSetKey [e.1, e.2]

def b62GeoTriangleKey (t : B62NormTriangle) : List Nat :=
  b62GeometricVertexSetKey [t.1, t.2.1, t.2.2]

def b62GeoTetrahedronKey (t : B62NormTetra) : List Nat :=
  b62GeometricVertexSetKey [t.1, t.2.1, t.2.2.1, t.2.2.2]

/-- The selected geometric C³ carrier, generated from retained B4 tetrahedra. -/
def b62GeometricC3Carrier : List (List Nat) :=
  b62PuncturedGridTetrahedronChain.terms.map fun term => b62GeoTetrahedronKey term.2

/-- Independently enumerate each retained B4 tetrahedron's four 2-faces. -/
def b62GeometricC2CarrierOccurrences : List (List Nat) :=
  b62PuncturedGridTetrahedronChain.terms.bind fun term =>
    let t := term.2
    [b62GeoTriangleKey (t.2.1, t.2.2.1, t.2.2.2),
     b62GeoTriangleKey (t.1, t.2.2.1, t.2.2.2),
     b62GeoTriangleKey (t.1, t.2.1, t.2.2.2),
     b62GeoTriangleKey (t.1, t.2.1, t.2.2.1)]

def b62GeometricC2Carrier : List (List Nat) :=
  b62GeometricC2CarrierOccurrences.eraseDups

/-- Independently enumerate each retained B4 tetrahedron's six 1-faces. -/
def b62GeometricC1CarrierOccurrences : List (List Nat) :=
  b62PuncturedGridTetrahedronChain.terms.bind fun term =>
    let t := term.2
    [b62GeoEdgeKey (t.1, t.2.1), b62GeoEdgeKey (t.1, t.2.2.1),
     b62GeoEdgeKey (t.1, t.2.2.2), b62GeoEdgeKey (t.2.1, t.2.2.1),
     b62GeoEdgeKey (t.2.1, t.2.2.2), b62GeoEdgeKey (t.2.2.1, t.2.2.2)]

def b62GeometricC1Carrier : List (List Nat) :=
  b62GeometricC1CarrierOccurrences.eraseDups

/-- Independently enumerate each retained B4 tetrahedron's four 0-faces. -/
def b62GeometricC0CarrierOccurrences : List (List Nat) :=
  b62PuncturedGridTetrahedronChain.terms.bind fun term =>
    let t := term.2
    [b62GeometricVertexSetKey [t.1], b62GeometricVertexSetKey [t.2.1],
     b62GeometricVertexSetKey [t.2.2.1], b62GeometricVertexSetKey [t.2.2.2]]

def b62GeometricC0Carrier : List (List Nat) :=
  b62GeometricC0CarrierOccurrences.eraseDups

/-- Tuple-normalized B6 keys interpreted as unordered geometric vertex sets. -/
def b62NormalizedC3AsGeometric : List (List Nat) :=
  b62PuncturedNormalizedTetrahedronKeys.map b62GeoTetrahedronKey

def b62NormalizedC2AsGeometric : List (List Nat) :=
  b62PuncturedNormalizedTriangleKeys.map b62GeoTriangleKey

def b62NormalizedC1AsGeometric : List (List Nat) :=
  b62PuncturedNormalizedEdgeKeys.map b62GeoEdgeKey

def b62NormalizedC0AsGeometric : List (List Nat) :=
  b62PuncturedNormalizedVertexKeys.map fun v => b62GeometricVertexSetKey [v]

/-- Finite executable extensional equality of list-backed carrier sets. -/
def b62FiniteListSetEq {α : Type} [DecidableEq α] (xs ys : List α) : Bool :=
  xs.all (fun value => decide (value ∈ ys)) &&
    ys.all (fun value => decide (value ∈ xs))

/-- The canonical tuple keys map onto the independently enumerated geometric
C³ simplex carrier on this finite fixture. -/
theorem b62_punctured_geometric_C3_carrier_correspondence :
    b62FiniteListSetEq b62NormalizedC3AsGeometric b62GeometricC3Carrier = true := by
  decide

theorem b62_punctured_geometric_C2_carrier_correspondence :
    b62FiniteListSetEq b62NormalizedC2AsGeometric b62GeometricC2Carrier = true := by
  decide

theorem b62_punctured_geometric_C1_carrier_correspondence :
    b62FiniteListSetEq b62NormalizedC1AsGeometric b62GeometricC1Carrier = true := by
  decide

theorem b62_punctured_geometric_C0_carrier_correspondence :
    b62FiniteListSetEq b62NormalizedC0AsGeometric b62GeometricC0Carrier = true := by
  decide

/-- The set-valued correspondence is injective degree by degree: distinct
canonical tuple keys do not collide after forgetting orientation/order. -/
theorem b62_punctured_geometric_C3_no_collisions :
    b62NormalizedC3AsGeometric.Nodup := by decide

theorem b62_punctured_geometric_C2_no_collisions :
    b62NormalizedC2AsGeometric.Nodup := by decide

theorem b62_punctured_geometric_C1_no_collisions :
    b62NormalizedC1AsGeometric.Nodup := by decide

theorem b62_punctured_geometric_C0_no_collisions :
    b62NormalizedC0AsGeometric.Nodup := by decide

/-- Finite setwise carrier counts, kept separate from coefficient and
homology dimensions. -/
theorem b62_punctured_geometric_carrier_counts :
    (b62NormalizedC3AsGeometric.length,
     b62NormalizedC2AsGeometric.length,
     b62NormalizedC1AsGeometric.length,
     b62NormalizedC0AsGeometric.length) = (24, 72, 72, 24) := by
  decide

structure B62FiniteGeometricCarrierCorrespondence : Prop where
  c3 : b62FiniteListSetEq b62NormalizedC3AsGeometric b62GeometricC3Carrier = true
  c2 : b62FiniteListSetEq b62NormalizedC2AsGeometric b62GeometricC2Carrier = true
  c1 : b62FiniteListSetEq b62NormalizedC1AsGeometric b62GeometricC1Carrier = true
  c0 : b62FiniteListSetEq b62NormalizedC0AsGeometric b62GeometricC0Carrier = true
  c3Injective : b62NormalizedC3AsGeometric.Nodup
  c2Injective : b62NormalizedC2AsGeometric.Nodup
  c1Injective : b62NormalizedC1AsGeometric.Nodup
  c0Injective : b62NormalizedC0AsGeometric.Nodup

theorem b62_punctured_finite_geometric_carrier_correspondence :
    B62FiniteGeometricCarrierCorrespondence := by
  exact ⟨b62_punctured_geometric_C3_carrier_correspondence,
    b62_punctured_geometric_C2_carrier_correspondence,
    b62_punctured_geometric_C1_carrier_correspondence,
    b62_punctured_geometric_C0_carrier_correspondence,
    b62_punctured_geometric_C3_no_collisions,
    b62_punctured_geometric_C2_no_collisions,
    b62_punctured_geometric_C1_no_collisions,
    b62_punctured_geometric_C0_no_collisions⟩

end Block6_1
