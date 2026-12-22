import Block5_1.ExactValueBridge

namespace Block5_2

/-- Named symbolic targets are labels, not exact rational values. -/
inductive SymbolicConstant where
  | sqrt2 | sqrt3 | sqrt5 | phi | pi
  deriving DecidableEq, Repr

/-- Classification metadata is declared terminology, not a Lean proof of
    algebraicity or transcendence. -/
inductive SymbolicKind where
  | algebraic | transcendental
  deriving DecidableEq, Repr

def SymbolicConstant.kind : SymbolicConstant → SymbolicKind
  | .sqrt2 | .sqrt3 | .sqrt5 | .phi => .algebraic
  | .pi => .transcendental

/-- A value is either an exact QFrac pair or an uninterpreted symbolic target. -/
inductive ExactOrSymbolic where
  | exact (value : Block5_1.QFrac)
  | symbolic (target : SymbolicConstant)
  deriving DecidableEq, Repr

/-- Constructor disjointness is a type-level distinction, not an irrationality
    theorem about the denoted mathematical constants. -/
theorem exact_symbolic_constructors_disjoint
    (q : Block5_1.QFrac) (c : SymbolicConstant) :
    ExactOrSymbolic.exact q ≠ ExactOrSymbolic.symbolic c := by
  intro h
  cases h

abbrev RationalSequence := Nat → Block5_1.QFrac

/-- A rational approximation sequence carries an explicit ordered error
    contract. Its target semantics and error metric must be supplied. -/
structure OrderedErrorSpace (Error : Type) where
  nonnegative : Error → Prop
  le : Error → Error → Prop
  lt : Error → Error → Prop
  zero : Error

structure ApproximationCertificate (Target Error : Type)
    (order : OrderedErrorSpace Error) where
  target : Target
  terms : RationalSequence
  distance : Block5_1.QFrac → Target → Error
  errorBound : Nat → Error
  errorBound_nonnegative : ∀ n, order.nonnegative (errorBound n)
  error_bounded : ∀ n, order.le (distance (terms n) target) (errorBound n)
  errorBound_tends_to_zero : ∀ ε, order.nonnegative ε → order.lt (order.zero) ε →
    ∃ N, ∀ n, N ≤ n → order.lt (errorBound n) ε

/-- A certificate for any one of the requested symbolic constants. No concrete
    certificate is claimed until an ordered target model is provided. -/
structure ConstantApproximation (c : SymbolicConstant) (Error : Type)
    (order : OrderedErrorSpace Error) where
  certificate : ApproximationCertificate SymbolicConstant Error order
  target_is_constant : certificate.target = c

def requestedConstants : List SymbolicConstant :=
  [.sqrt2, .sqrt3, .sqrt5, .phi, .pi]

theorem requestedConstants_length : requestedConstants.length = 5 := rfl

end Block5_2
