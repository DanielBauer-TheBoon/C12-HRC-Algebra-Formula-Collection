/- Block 5.0 foundational symbolic carriers. No physical interpretation is supplied. -/
import Std
namespace Block5_0

/-- A finite carrier represented by its index type. -/
abbrev FiniteCarrier (n : Nat) := Fin n

/-- A dimension index is a position only; it carries no unit or physical dimension. -/
abbrev DimensionIndex (d : Nat) := Fin d

/-- A finite state vector over a caller-supplied scalar carrier. -/
abbrev VectorState (Scalar : Type) (d : Nat) := DimensionIndex d → Scalar

/-- Event type labels are distinct from occurrence identifiers. -/
structure EventType (n : Nat) where
  code : Fin n
  deriving DecidableEq, Repr

/-- Event identities name occurrences in a ledger. -/
structure EventId (n : Nat) where
  code : Fin n
  deriving DecidableEq, Repr

/-- One occurrence has its own identity and a separately typed event label. -/
structure EventOccurrence (typeCount idCount : Nat) where
  id : EventId idCount
  kind : EventType typeCount
  deriving DecidableEq, Repr

/-- Observation carrier paired with the state from which it is recorded. -/
structure TypedObservation (State Observation : Type) where
  state : State
  value : Observation

inductive PortDirection where
  | input
  | output
  deriving DecidableEq, Repr

/-- Port metadata is typed by its payload; matching laws belong to B5.6. -/
structure TypedPort (Payload : Type) where
  label : String
  direction : PortDirection
  payload : Payload

/-- Comparison categories are separate labels, not implied equivalences. -/
inductive ComparisonLevel where
  | typeCorrespondence
  | structuralCorrespondence
  | transitionCorrespondence
  | interventionCorrespondence
  | observationCorrespondence
  | analogy
  | empiricalComparison
  deriving DecidableEq, Repr

/-- The event label can be recovered independently from the occurrence identity. -/
def occurrenceKind {typeCount idCount : Nat}
    (occurrence : EventOccurrence typeCount idCount) : EventType typeCount :=
  occurrence.kind

/-- Different event identities imply different occurrences, even if labels coincide. -/
theorem distinct_occurrence_of_distinct_id
    {typeCount idCount : Nat}
    (left right : EventOccurrence typeCount idCount)
    (different : left.id ≠ right.id) : left ≠ right := by
  intro equal
  apply different
  exact congrArg EventOccurrence.id equal

/-- Concrete witness: equal event types do not identify two ledger occurrences. -/
theorem same_kind_distinct_ids_exist :
    ∃ left right : EventOccurrence 1 2,
      left.kind = right.kind ∧ left.id ≠ right.id := by
  refine ⟨⟨⟨0⟩, ⟨0⟩⟩, ⟨⟨1⟩, ⟨0⟩⟩, ?_, ?_⟩
  · rfl
  · decide

end Block5_0
