import Block5_1.ExactValueBridge

namespace Block5_1

/-- Formal dimension exponents; coordinates are symbolic indices, not SI units. -/
abbrev FormalDimension (baseCount : Nat) := Fin baseCount → Int

def dimensionAdd {baseCount : Nat}
    (left right : FormalDimension baseCount) : FormalDimension baseCount :=
  fun i => left i + right i

def dimensionScale {baseCount : Nat} (factor : Int)
    (dimension : FormalDimension baseCount) : FormalDimension baseCount :=
  fun i => factor * dimension i

def zeroFormalDimension {baseCount : Nat} : FormalDimension baseCount := fun _ => 0

def unitFormalDimension {baseCount : Nat} : FormalDimension baseCount := fun _ => 1

theorem zero_unit_dimensions_distinct :
    zeroFormalDimension (baseCount := 1) ≠ unitFormalDimension (baseCount := 1) := by
  intro h
  have h0 := congrFun h ⟨0, by decide⟩
  simp [zeroFormalDimension, unitFormalDimension] at h0

theorem dimensionAdd_comm {baseCount : Nat}
    (left right : FormalDimension baseCount) :
    dimensionAdd left right = dimensionAdd right left := by
  funext i
  simp [dimensionAdd, Int.add_comm]

/-- A rational quantity carries a formal exponent vector. -/
structure Quantity (baseCount : Nat) where
  dimension : FormalDimension baseCount
  value : QFrac

def quantityMul {baseCount : Nat}
    (left right : Quantity baseCount) : Quantity baseCount :=
  { dimension := dimensionAdd left.dimension right.dimension
    value := Block4_1.qfracMul left.value right.value }

def quantityAdd {baseCount : Nat}
    (left right : Quantity baseCount)
    (sameDimension : left.dimension = right.dimension) : Quantity baseCount :=
  { dimension := left.dimension
    value := qfracAdd left.value right.value }

def quantitySub {baseCount : Nat}
    (left right : Quantity baseCount)
    (sameDimension : left.dimension = right.dimension) : Quantity baseCount :=
  { dimension := left.dimension
    value := qfracSub left.value right.value }

end Block5_1
