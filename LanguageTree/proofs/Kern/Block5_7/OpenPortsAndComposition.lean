import Block5_6.InterventionsAndLedger
import block_4_5.ScaleInvarianceAndGluing

namespace Block5_7

/-- A matched output/input pair has the same payload type, label and value. -/
structure PortMatch (Payload : Type) where
  outputPort : Block5_0.TypedPort Payload
  inputPort : Block5_0.TypedPort Payload
  output_direction : outputPort.direction = .output
  input_direction : inputPort.direction = .input
  labels_match : outputPort.label = inputPort.label
  payloads_match : outputPort.payload = inputPort.payload

structure OpenPortSystem (Payload : Type) where
  inputs : List (Block5_0.TypedPort Payload)
  outputs : List (Block5_0.TypedPort Payload)
  boundary : Int
  residualR : Int
  total : Int
  balance : total = boundary + residualR

/-- Composition witness: the caller supplies the residual boundary lists after
    matching. Their derivation is explicit and belongs to the adapter. -/
structure OpenPortComposition (Payload : Type) where
  left : OpenPortSystem Payload
  right : OpenPortSystem Payload
  connection : PortMatch Payload
  output_occurs_in_children : connection.outputPort ∈ left.outputs ++ right.outputs
  input_occurs_in_children : connection.inputPort ∈ left.inputs ++ right.inputs
  externalInputs : List (Block5_0.TypedPort Payload)
  externalOutputs : List (Block5_0.TypedPort Payload)
  input_partition : left.inputs ++ right.inputs = externalInputs ++ [connection.inputPort]
  output_partition : left.outputs ++ right.outputs = externalOutputs ++ [connection.outputPort]
  residualBoundary : Int
  residualR : Int
  total : Int
  balance : total = residualBoundary + residualR

structure BoundaryLedger where
  externalBoundary : Int
  residualR : Int
  total : Int
  balance : total = externalBoundary + residualR

def composeLedger (A B : BoundaryLedger) : BoundaryLedger where
  externalBoundary := A.externalBoundary + B.externalBoundary
  residualR := A.residualR + B.residualR
  total := A.total + B.total
  balance := by rw [A.balance, B.balance]; omega

theorem composeLedger_associative (A B C : BoundaryLedger) :
    composeLedger (composeLedger A B) C =
      composeLedger A (composeLedger B C) := by
  cases A with
  | mk aExt aR aTot ha =>
    cases B with
    | mk bExt bR bTot hb =>
      cases C with
      | mk cExt cR cTot hc =>
        simp [composeLedger, Int.add_assoc]

/-- Adapt only the exact B4.5 interface theorem. The disjointness and seam
    cancellation hypotheses remain visible at this boundary. -/
structure B45GluingContract (m n p : Nat) where
  left : Block4_5.SubgridCluster m n p
  right : Block4_5.SubgridCluster m n p
  flux : Block4_2.LayerFlux3 m n p
  disjoint : Block4_5.DisjointSubgrids left.region right.region
  seamCancellation : left.seamFlux flux + right.seamFlux flux = 0

theorem b45_glued_boundary_equals_outer (m n p : Nat)
    (contract : B45GluingContract m n p) :
    Block4_2.subgridBoundaryFluxNumerator
      (Block4_5.unionSubgrid contract.left.region contract.right.region)
      contract.flux =
      contract.left.outerBoundary contract.flux +
        contract.right.outerBoundary contract.flux :=
  Block4_5.subgrid_cluster_gluing contract.left contract.right contract.flux
    contract.disjoint contract.seamCancellation

/-- A B4.5 gluing contract contributes a typed proof of its boundary component;
    it does not assert anything about unrelated empirical residuals. -/
def b45BoundaryLedger {m n p : Nat} (contract : B45GluingContract m n p) :
    BoundaryLedger where
  externalBoundary := contract.left.outerBoundary contract.flux +
    contract.right.outerBoundary contract.flux
  residualR := 0
  total := Block4_2.subgridBoundaryFluxNumerator
    (Block4_5.unionSubgrid contract.left.region contract.right.region) contract.flux
  balance := by
    rw [b45_glued_boundary_equals_outer]
    omega

/-- A typed open network retains exposed boundaries, the list of witnessed
    internal matches, and its independent boundary/residual ledger. -/
structure PortNetwork (Payload : Type) where
  inputs : List (Block5_0.TypedPort Payload)
  outputs : List (Block5_0.TypedPort Payload)
  connections : List (PortMatch Payload)
  accounting : BoundaryLedger

def assembleNetworks {Payload : Type} (A B : PortNetwork Payload) :
    PortNetwork Payload where
  inputs := A.inputs ++ B.inputs
  outputs := A.outputs ++ B.outputs
  connections := A.connections ++ B.connections
  accounting := composeLedger A.accounting B.accounting

theorem assembleNetworks_associative {Payload : Type}
    (A B C : PortNetwork Payload) :
    assembleNetworks (assembleNetworks A B) C =
      assembleNetworks A (assembleNetworks B C) := by
  cases A with
  | mk ai ao am aLedger =>
    cases B with
    | mk bi bo bm bLedger =>
      cases C with
      | mk ci co cm cLedger =>
        cases aLedger with
        | mk ae ar aTotal ab =>
          cases bLedger with
          | mk be br bTotal bb =>
            cases cLedger with
            | mk ce cr cTotal cb =>
              simp [assembleNetworks, composeLedger, List.append_assoc, Int.add_assoc]

/-- A checked binary gluing seeds a network with the exact exposed partitions
    and records the matched ports. The B4.5 balance remains a separate ledger. -/
def networkOfComposition {Payload : Type}
    (composition : OpenPortComposition Payload) : PortNetwork Payload where
  inputs := composition.externalInputs
  outputs := composition.externalOutputs
  connections := [composition.connection]
  accounting := ⟨composition.residualBoundary, composition.residualR,
    composition.total, composition.balance⟩

theorem networkOfComposition_keeps_match {Payload : Type}
    (composition : OpenPortComposition Payload) :
    (networkOfComposition composition).connections = [composition.connection] := rfl

end Block5_7
