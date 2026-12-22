import Block6_1.GeometricSubcomplexCorrespondence

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-!
Signed finite orientation bridge for the selected punctured 3×3×3 fixture.
The geometric basis uses sorted vertex-code lists; the orientation convention
is the alternating simplex boundary. B4's exact ordered-tuple boundary chains
are mapped coefficient-preservingly through the already proved B6 normalizers.
The three boundary-naturality equations below are checked coefficientwise on
the complete finite geometric carriers.
-/

namespace Block6_1

open Block4_1
open GeometryGrammarV01

/-- The oriented geometric edge boundary on a sorted two-vertex key. -/
def b62GeometricBoundary1 : List Nat → List (Int × List Nat)
  | [a, b] => [(-1, [a]), (1, [b])]
  | _ => []

/-- The oriented geometric triangle boundary on a sorted three-vertex key. -/
def b62GeometricBoundary2 : List Nat → List (Int × List Nat)
  | [a, b, c] => [(1, [b, c]), (-1, [a, c]), (1, [a, b])]
  | _ => []

/-- The oriented geometric tetrahedron boundary on a sorted four-vertex key. -/
def b62GeometricBoundary3 : List Nat → List (Int × List Nat)
  | [a, b, c, d] =>
      [(1, [b, c, d]), (-1, [a, c, d]), (1, [a, b, d]), (-1, [a, b, c])]
  | _ => []

/-- Coefficient-preserving linear extension of the geometric orientation map. -/
def b62GeometricChainMap {α : Type} (key : α → List Nat)
    (c : IntegerChain α) : IntegerChain (List Nat) :=
  ⟨c.terms.map fun term => (term.1, key term.2)⟩

/-- The selected normalized B4 C³ chain represented in the geometric oriented
basis. Its signs are exactly B4 orientation weights times tuple-normalizer parity. -/
def b62SignedGeometricC3 : IntegerChain (List Nat) :=
  b62GeometricChainMap b62GeoTetrahedronKey
    (b62NormalizeTetrahedronChain b62PuncturedGridTetrahedronChain)

/-- The selected B6 normalized C² chain in the geometric oriented basis. -/
def b62SignedGeometricC2 : IntegerChain (List Nat) :=
  b62GeometricChainMap b62GeoTriangleKey b62PuncturedGridBoundary

/-- The selected normalized C¹ and C⁰ chains in the same geometric basis. -/
def b62SignedGeometricC1 : IntegerChain (List Nat) :=
  b62GeometricChainMap b62GeoEdgeKey
    (b62NormalizeEdgeChain (boundary2 b62PuncturedGridBoundary))

def b62SignedGeometricC0 : IntegerChain (List Nat) :=
  b62GeometricChainMap (fun v => b62GeometricVertexSetKey [v])
    (boundary1 (b62NormalizeEdgeChain (boundary2 b62PuncturedGridBoundary)))

/-- Finite coefficientwise equality on a declared geometric carrier. -/
def b62GeometricCoefficientAgreement (keys : List (List Nat))
    (left right : IntegerChain (List Nat)) : Bool :=
  keys.all fun key => decide (chainCoefficient left key = chainCoefficient right key)

/-- The normalized B4 tetrahedron boundary equals the alternating geometric
boundary after the signed tuple-to-geometric map. -/
theorem b62_signed_C3_boundary_naturality :
    b62GeometricCoefficientAgreement b62GeometricC2Carrier
      (chainBoundary b62GeometricBoundary3 b62SignedGeometricC3)
      b62SignedGeometricC2 = true := by
  decide

/-- The normalized B4 triangle boundary equals the alternating geometric
boundary after the signed tuple-to-geometric map. -/
theorem b62_signed_C2_boundary_naturality :
    b62GeometricCoefficientAgreement b62GeometricC1Carrier
      (chainBoundary b62GeometricBoundary2 b62SignedGeometricC2)
      b62SignedGeometricC1 = true := by
  decide

/-- The normalized B4 edge boundary equals the geometric endpoint boundary. -/
theorem b62_signed_C1_boundary_naturality :
    b62GeometricCoefficientAgreement b62GeometricC0Carrier
      (chainBoundary b62GeometricBoundary1 b62SignedGeometricC1)
      b62SignedGeometricC0 = true := by
  decide

/-- Coefficient-sign image of an arbitrary ordered B4 tuple in each degree.
These are the frozen B6 orientation signs paired with the canonical key. -/
def b62SignedEdgeImage (e : B62NormEdge) : List (Int × List Nat) :=
  b62NormalizeEdgeTerms e |>.map fun term => (term.1, b62GeoEdgeKey term.2)

def b62SignedTriangleImage (t : B62NormTriangle) : List (Int × List Nat) :=
  b62NormalizeTriangleTerms t |>.map fun term => (term.1, b62GeoTriangleKey term.2)

def b62SignedTetrahedronImage (t : B62NormTetra) : List (Int × List Nat) :=
  b62NormalizeTetrahedronTerms t |>.map fun term => (term.1, b62GeoTetrahedronKey term.2)

structure B62SignedGeometricBoundaryContract : Prop where
  c3Boundary : b62GeometricCoefficientAgreement b62GeometricC2Carrier
    (chainBoundary b62GeometricBoundary3 b62SignedGeometricC3)
    b62SignedGeometricC2 = true
  c2Boundary : b62GeometricCoefficientAgreement b62GeometricC1Carrier
    (chainBoundary b62GeometricBoundary2 b62SignedGeometricC2)
    b62SignedGeometricC1 = true
  c1Boundary : b62GeometricCoefficientAgreement b62GeometricC0Carrier
    (chainBoundary b62GeometricBoundary1 b62SignedGeometricC1)
    b62SignedGeometricC0 = true

theorem b62_punctured_signed_geometric_boundary_contract :
    B62SignedGeometricBoundaryContract := by
  exact ⟨b62_signed_C3_boundary_naturality,
    b62_signed_C2_boundary_naturality,
    b62_signed_C1_boundary_naturality⟩

/-- The selected finite signed bridge packages the setwise bijection from
Audit 024 together with coefficientwise boundary naturality in every degree. -/
structure B62SignedGeometricOrientationContract : Prop where
  carrierBijection : B62FiniteGeometricCarrierCorrespondence
  boundaryNaturality : B62SignedGeometricBoundaryContract

theorem b62_punctured_signed_geometric_orientation_contract :
    B62SignedGeometricOrientationContract := by
  exact ⟨b62_punctured_finite_geometric_carrier_correspondence,
    b62_punctured_signed_geometric_boundary_contract⟩

end Block6_1
