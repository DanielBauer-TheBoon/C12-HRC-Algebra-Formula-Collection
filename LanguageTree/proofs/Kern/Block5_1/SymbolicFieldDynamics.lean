import Block5_1.InteriorFlow
import Block5_1.EnergyArrest

namespace Block5_1

/-- The outward channel is explicitly output-typed and separately valued. -/
structure OutwardSupportChannel (baseCount : Nat) where
  port : Block5_0.TypedPort QFrac
  outputDirection : port.direction = Block5_0.PortDirection.output
  quantity : Quantity baseCount
  payloadMatches :
    qfracValueEq port.payload quantity.value

def OutwardSupportMatchesR {baseCount : Nat}
    (channel : OutwardSupportChannel baseCount)
    (ledger : EnergyLedger baseCount) : Prop :=
  channel.quantity.dimension = ledger.support.dimension ∧
    qfracValueEq channel.quantity.value ledger.support.value

inductive FieldBeat where
  | energyArrest
  | outwardSupport
  | closedInteriorFlow
  | energyBalance
  deriving DecidableEq, Repr

def fourBeatOrder : List FieldBeat :=
  [.energyArrest, .outwardSupport, .closedInteriorFlow, .energyBalance]

theorem fourBeatOrder_length : fourBeatOrder.length = 4 := rfl

/-- A four-beat symbolic witness. It states contracts; it does not define dynamics. -/
structure FourBeatFieldCycle
    (typeCount idCount baseCount m n p : Nat) where
  ledger : EnergyLedger baseCount
  arrest : EnergyArrestRecord typeCount idCount baseCount
  arrestIsActive : arrest.status = EnergyArrestStatus.arrested
  outwardSupport : OutwardSupportChannel baseCount
  supportMatchesResidual :
    OutwardSupportMatchesR outwardSupport ledger
  subgrid : Block4_2.Subgrid m n p
  flux : Block4_2.LayerFlux3 m n p
  sourceSink : Block4_2.LocalSourceSink m n p
  localBalance : ∀ cell, subgrid.cells cell = true →
    Block4_2.LocalCellBalance flux sourceSink cell
  interiorClosed : ClosedInteriorFlow subgrid flux
  energyBalance : EnergyBalance ledger

/-- The cycle's closed interior has no aggregate source/sink loss under B4.2 premises. -/
theorem fourBeatFieldCycle_interiorConserved
    {typeCount idCount baseCount m n p : Nat}
    (cycle : FourBeatFieldCycle typeCount idCount baseCount m n p) :
    Block4_2.sumCubeCellsInt (fun cell =>
        Block4_2.selectedInt (cycle.subgrid.cells cell) * cycle.sourceSink.source cell) -
      Block4_2.sumCubeCellsInt (fun cell =>
        Block4_2.selectedInt (cycle.subgrid.cells cell) * cycle.sourceSink.sink cell) = 0 :=
  closedInterior_zero_source_sink cycle.subgrid cycle.flux cycle.sourceSink
    cycle.localBalance cycle.interiorClosed

end Block5_1
