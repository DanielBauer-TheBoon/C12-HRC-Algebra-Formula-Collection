import Block5_1.FormalDimensions

namespace Block5_1

/-- Independent energy, mass, speed, and support values on exact QFrac pairs. -/
structure EnergyLedger (baseCount : Nat) where
  energy : Quantity baseCount
  mass : Quantity baseCount
  speed : Quantity baseCount
  support : Quantity baseCount
  energyDimension :
    energy.dimension =
      dimensionAdd mass.dimension (dimensionAdd speed.dimension speed.dimension)
  supportDimension : support.dimension = energy.dimension

def inertialQuantity {baseCount : Nat}
    (ledger : EnergyLedger baseCount) : Quantity baseCount :=
  quantityMul ledger.mass (quantityMul ledger.speed ledger.speed)

def energyRhs {baseCount : Nat}
    (ledger : EnergyLedger baseCount) : Quantity baseCount :=
  quantityAdd (inertialQuantity ledger) ledger.support
    (ledger.energyDimension.symm.trans ledger.supportDimension.symm)

/-- p_E is E - (m*c^2 + R), represented as an exact QFrac pair. -/
def pE {baseCount : Nat} (ledger : EnergyLedger baseCount) : QFrac :=
  qfracSub ledger.energy.value (energyRhs ledger).value

/-- The stated symbolic energy equation is a predicate, not a definition of R. -/
def EnergyBalance {baseCount : Nat} (ledger : EnergyLedger baseCount) : Prop :=
  qfracValueEq ledger.energy.value (energyRhs ledger).value

def BalanceResidualZero {baseCount : Nat}
    (ledger : EnergyLedger baseCount) : Prop :=
  qfracValueEq (pE ledger) qfracZero

theorem energyBalance_iff_pE_zero {baseCount : Nat}
    (ledger : EnergyLedger baseCount) :
    EnergyBalance ledger ↔ BalanceResidualZero ledger := by
  simpa [EnergyBalance, BalanceResidualZero, pE] using
    (qfracSub_valueEq_zero ledger.energy.value (energyRhs ledger).value).symm

/-- A concrete exact-rational counterexample: E=0, m=1, c=1, R=0. -/
def zeroDimension {baseCount : Nat} : FormalDimension baseCount := fun _ => 0

def qfracOne : QFrac := ⟨1, ⟨1, by decide⟩⟩

def balanceCounterexample : EnergyLedger 1 where
  energy := ⟨zeroDimension, qfracZero⟩
  mass := ⟨zeroDimension, qfracOne⟩
  speed := ⟨zeroDimension, qfracOne⟩
  support := ⟨zeroDimension, qfracZero⟩
  energyDimension := by
    funext i
    simp [zeroDimension, dimensionAdd]
  supportDimension := by
    funext i
    simp [zeroDimension]

theorem balance_is_not_definitional :
    ¬ EnergyBalance balanceCounterexample := by
  intro h
  simp [EnergyBalance, energyRhs, inertialQuantity, quantityMul,
    quantityAdd, qfracValueEq, Block4_1.qfracCrossEq,
    Block4_1.qfracMul, qfracAdd, balanceCounterexample,
    qfracOne, qfracZero, zeroDimension, dimensionAdd] at h

end Block5_1
