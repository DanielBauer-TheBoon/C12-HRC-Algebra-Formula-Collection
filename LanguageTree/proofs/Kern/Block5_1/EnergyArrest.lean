import Block5_1.EnergyLedger
import Block5_0.CausalFoundation

namespace Block5_1

inductive EnergyArrestStatus where
  | running
  | arrested
  deriving DecidableEq, Repr

/-- Arrest is an event/status marker; it carries no conservation law by itself. -/
structure EnergyArrestRecord (typeCount idCount baseCount : Nat) where
  event : Block5_0.EventOccurrence typeCount idCount
  status : EnergyArrestStatus
  selectedQuantity : Quantity baseCount

/-- Optional preservation premise, kept separate from arrest status. -/
def ArrestPreservation {baseCount : Nat}
    (before after : Quantity baseCount) : Prop :=
  qfracValueEq before.value after.value

theorem arrest_preserves_selectedQuantity {baseCount : Nat}
    {before after : Quantity baseCount}
    (preservation : ArrestPreservation before after) :
    qfracValueEq before.value after.value := preservation

/-- A transition record keeps before/after values separate from the arrest marker. -/
structure ArrestTransition (typeCount idCount baseCount : Nat) where
  arrest : EnergyArrestRecord typeCount idCount baseCount
  before : Quantity baseCount
  after : Quantity baseCount

/-- Counterexample: an arrested event can coexist with unequal selected values. -/
def arrestWithoutPreservation : ArrestTransition 1 1 1 where
  arrest := {
    event := ⟨⟨0⟩, ⟨0⟩⟩
    status := EnergyArrestStatus.arrested
    selectedQuantity := ⟨zeroFormalDimension, qfracZero⟩ }
  before := ⟨zeroFormalDimension, qfracZero⟩
  after := ⟨zeroFormalDimension, qfracOne⟩

theorem arrest_marker_alone_does_not_preserve :
    ∃ transition : ArrestTransition 1 1 1,
      transition.arrest.status = EnergyArrestStatus.arrested ∧
      ¬ ArrestPreservation transition.before transition.after := by
  refine ⟨arrestWithoutPreservation, rfl, ?_⟩
  intro preserved
  simp [ArrestPreservation, qfracValueEq, Block4_1.qfracCrossEq,
    arrestWithoutPreservation, qfracZero, qfracOne, zeroFormalDimension] at preserved

end Block5_1
