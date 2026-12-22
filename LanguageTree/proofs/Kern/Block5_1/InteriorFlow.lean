import block_4_2.FluxCoupling

namespace Block5_1

/-- Closedness means zero explicit outer-boundary flux on this finite B4.2 subgrid. -/
structure ClosedInteriorFlow {m n p : Nat}
    (subgrid : Block4_2.Subgrid m n p)
    (flux : Block4_2.LayerFlux3 m n p) : Prop where
  noBoundaryLoss :
    Block4_2.subgridBoundaryFluxNumerator subgrid flux = 0

/-- B4.2 local balance plus zero boundary flux forces zero aggregate source-minus-sink. -/
theorem closedInterior_zero_source_sink {m n p : Nat}
    (subgrid : Block4_2.Subgrid m n p)
    (flux : Block4_2.LayerFlux3 m n p)
    (sourceSink : Block4_2.LocalSourceSink m n p)
    (localBalance : ∀ cell, subgrid.cells cell = true →
      Block4_2.LocalCellBalance flux sourceSink cell)
    (closed : ClosedInteriorFlow subgrid flux) :
    Block4_2.sumCubeCellsInt (fun cell =>
        Block4_2.selectedInt (subgrid.cells cell) * sourceSink.source cell) -
      Block4_2.sumCubeCellsInt (fun cell =>
        Block4_2.selectedInt (subgrid.cells cell) * sourceSink.sink cell) = 0 := by
  calc
    _ = Block4_2.subgridBoundaryFluxNumerator subgrid flux :=
      Block4_2.subgrid_source_sink_balance subgrid flux sourceSink localBalance
    _ = 0 := closed.noBoundaryLoss

end Block5_1
