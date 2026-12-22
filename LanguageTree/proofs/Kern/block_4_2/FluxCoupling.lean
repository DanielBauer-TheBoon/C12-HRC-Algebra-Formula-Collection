import block_2_3.CubeInterface
import block_4_0.CartierFoataHeap
import block_4_1.DiscreteVectorCalculus

namespace Block4_2

open GeometryGrammarV01

abbrev CubeVertex3 (m n p : Nat) := Block2_3.CubeVertex m n p
abbrev CubeEdge3 (m n p : Nat) := Block2_3.CubeEdge m n p
abbrev CubeFace3 (m n p : Nat) := Block2_3.CubeFace m n p
abbrev CubeCell3 (m n p : Nat) := Block2_3.CubeCell m n p

/-- A subgrid is an explicit finite set of elementary cells. -/
structure Subgrid (m n p : Nat) where
  cells : CubeCell3 m n p → Bool

/-- A layer is an explicit finite selection of oriented square faces. -/
abbrev Layer (m n p : Nat) := CubeFace3 m n p → Bool

/-- Exact rational cochain data with a single positive common denominator. -/
structure FluxCochain (α : Type) where
  denominator : PositiveDenominator
  numerator : α → Int

def fluxValue {α : Type} (f : FluxCochain α) (x : α) : QFrac :=
  ⟨f.numerator x, f.denominator⟩

abbrev EdgeFlux3 (m n p : Nat) := FluxCochain (CubeEdge3 m n p)
abbrev LayerFlux3 (m n p : Nat) := FluxCochain (CubeFace3 m n p)

/-- A vertex lies in a cubical cell when each coordinate is one of that cell's
two endpoint coordinates. -/
def vertexInCell {m n p : Nat} (cell : CubeCell3 m n p)
    (vertex : CubeVertex3 m n p) : Prop :=
  (vertex.1 = cell.1.castSucc ∨ vertex.1 = cell.1.succ) ∧
  (vertex.2.1 = cell.2.1.castSucc ∨ vertex.2.1 = cell.2.1.succ) ∧
  (vertex.2.2 = cell.2.2.castSucc ∨ vertex.2.2 = cell.2.2.succ)

def edgeEndpoints {m n p : Nat} (edge : CubeEdge3 m n p) :
    CubeVertex3 m n p × CubeVertex3 m n p :=
  match edge with
  | Sum.inl (i, j, k) => ((i.castSucc, j, k), (i.succ, j, k))
  | Sum.inr (Sum.inl (i, j, k)) => ((i, j.castSucc, k), (i, j.succ, k))
  | Sum.inr (Sum.inr (i, j, k)) => ((i, j, k.castSucc), (i, j, k.succ))

def edgeIncidentToCell {m n p : Nat} (edge : CubeEdge3 m n p)
    (cell : CubeCell3 m n p) : Prop :=
  vertexInCell cell (edgeEndpoints edge).1 ∧
    vertexInCell cell (edgeEndpoints edge).2

def edgeInSubgrid {m n p : Nat} (S : Subgrid m n p)
    (edge : CubeEdge3 m n p) : Prop :=
  ∃ cell, S.cells cell = true ∧ edgeIncidentToCell edge cell

/-- Edge fluxes restricted to an explicitly selected subgrid edge address set. -/
abbrev EdgeFluxOn {m n p : Nat} (S : Subgrid m n p) :=
  FluxCochain {e : CubeEdge3 m n p // edgeInSubgrid S e}

/-- Layer fluxes restricted to an explicitly selected face layer. -/
abbrev LayerFluxOn {m n p : Nat} (L : Layer m n p) :=
  FluxCochain {f : CubeFace3 m n p // L f = true}

def qfracZero : QFrac := ⟨0, ⟨1, by decide⟩⟩

/-- Exact negation preserves the positive denominator representation. -/
def qfracNeg (x : QFrac) : QFrac := ⟨-x.numerator, x.denominator⟩

theorem qfracNeg_involutive (x : QFrac) : qfracNeg (qfracNeg x) = x := by
  cases x
  simp [qfracNeg]

/-- Orientation bit `true` follows the carrier's positive axis orientation;
`false` reverses it. -/
def orientNumerator (z : Int) (positive : Bool) : Int :=
  if positive then z else -z

def orientFluxValue (f : FluxCochain α) (x : α) (positive : Bool) : QFrac :=
  ⟨orientNumerator (f.numerator x) positive, f.denominator⟩

theorem orientNumerator_reverse (z : Int) (positive : Bool) :
    orientNumerator z (!positive) = -orientNumerator z positive := by
  cases positive <;> simp [orientNumerator]

theorem orientFluxValue_reverse {α : Type} (f : FluxCochain α) (x : α)
    (positive : Bool) :
    orientFluxValue f x (!positive) = qfracNeg (orientFluxValue f x positive) := by
  cases positive <;> simp [orientFluxValue, qfracNeg, orientNumerator]

def fluxCochainNeg {α : Type} (f : FluxCochain α) : FluxCochain α :=
  ⟨f.denominator, fun x => -f.numerator x⟩

theorem fluxCochainNeg_involutive {α : Type} (f : FluxCochain α) :
    fluxCochainNeg (fluxCochainNeg f) = f := by
  cases f
  simp [fluxCochainNeg]

theorem edgeFlux_orientation_reverse {m n p : Nat} (f : EdgeFlux3 m n p)
    (e : CubeEdge3 m n p) (positive : Bool) :
    orientFluxValue f e (!positive) = qfracNeg (orientFluxValue f e positive) :=
  orientFluxValue_reverse f e positive

theorem layerFlux_orientation_reverse {m n p : Nat} (f : LayerFlux3 m n p)
    (face : CubeFace3 m n p) (positive : Bool) :
    orientFluxValue f face (!positive) = qfracNeg (orientFluxValue f face positive) :=
  orientFluxValue_reverse f face positive

private def cellBefore {n : Nat} (v : Fin (n + 1)) : Option (Fin n) :=
  if h : v.val = 0 then none else some ⟨v.val - 1, by omega⟩

private def cellAfter {n : Nat} (v : Fin (n + 1)) : Option (Fin n) :=
  if h : v.val = n then none else some ⟨v.val, by omega⟩

/-- The two possible incident cells on the negative and positive sides of a face.
`none` is an explicit exterior side of the finite cubical carrier. -/
def faceAdjacentCells {m n p : Nat} (face : CubeFace3 m n p) :
    Option (CubeCell3 m n p) × Option (CubeCell3 m n p) :=
  match face with
  | Sum.inl (i, j, k) =>
      (Option.map (fun x => (x, j, k)) (cellBefore i),
       Option.map (fun x => (x, j, k)) (cellAfter i))
  | Sum.inr (Sum.inl (i, j, k)) =>
      (Option.map (fun y => (i, y, k)) (cellBefore j),
       Option.map (fun y => (i, y, k)) (cellAfter j))
  | Sum.inr (Sum.inr (i, j, k)) =>
      (Option.map (fun z => (i, j, z)) (cellBefore k),
       Option.map (fun z => (i, j, z)) (cellAfter k))

def optionCellSelected {m n p : Nat} (S : Subgrid m n p)
    (side : Option (CubeCell3 m n p)) : Bool :=
  side.elim false S.cells

def boolXor (a b : Bool) : Bool := (a && !b) || (!a && b)

/-- The explicit subgrid boundary consists of faces with exactly one incident
selected cell. Exterior `none` sides count as unselected. -/
def subgridBoundaryLayer {m n p : Nat} (S : Subgrid m n p) : Layer m n p :=
  fun face =>
    let sides := faceAdjacentCells face
    boolXor (optionCellSelected S sides.1) (optionCellSelected S sides.2)

theorem subgridBoundaryLayer_spec {m n p : Nat} (S : Subgrid m n p)
    (face : CubeFace3 m n p) :
    subgridBoundaryLayer S face =
      boolXor (optionCellSelected S (faceAdjacentCells face).1)
        (optionCellSelected S (faceAdjacentCells face).2) := rfl

def cellBoundaryOutflowNumerator {m n p : Nat}
    (f : LayerFlux3 m n p) (cell : CubeCell3 m n p) : Int :=
  match cell with
  | (i, j, k) =>
      f.numerator (Sum.inl (i.succ, j, k)) -
      f.numerator (Sum.inl (i.castSucc, j, k)) +
      f.numerator (Sum.inr (Sum.inl (i, j.succ, k))) -
      f.numerator (Sum.inr (Sum.inl (i, j.castSucc, k))) +
      f.numerator (Sum.inr (Sum.inr (i, j, k.succ))) -
      f.numerator (Sum.inr (Sum.inr (i, j, k.castSucc)))

/-- Source is positive net outward flow; sink is positive net inward flow. This
is the local finite-cell conservation contract on common-denominator numerators. -/
structure LocalSourceSink (m n p : Nat) where
  denominator : PositiveDenominator
  source : CubeCell3 m n p → Int
  sink : CubeCell3 m n p → Int

def LocalCellBalance {m n p : Nat} (f : LayerFlux3 m n p)
    (ss : LocalSourceSink m n p) (cell : CubeCell3 m n p) : Prop :=
  f.denominator = ss.denominator ∧
  ss.source cell - ss.sink cell = cellBoundaryOutflowNumerator f cell

def localSourceSinkSwap {m n p : Nat} (ss : LocalSourceSink m n p) :
    LocalSourceSink m n p :=
  ⟨ss.denominator, ss.sink, ss.source⟩

theorem cellBoundaryOutflowNumerator_neg {m n p : Nat}
    (f : LayerFlux3 m n p) (cell : CubeCell3 m n p) :
    cellBoundaryOutflowNumerator (fluxCochainNeg f) cell =
      -cellBoundaryOutflowNumerator f cell := by
  rcases cell with ⟨i, j, k⟩
  simp [cellBoundaryOutflowNumerator, fluxCochainNeg]
  omega

theorem localBalance_orientation_reversal {m n p : Nat}
    (f : LayerFlux3 m n p) (ss : LocalSourceSink m n p)
    (cell : CubeCell3 m n p)
    (h : LocalCellBalance f ss cell) :
    LocalCellBalance (fluxCochainNeg f) (localSourceSinkSwap ss) cell := by
  refine ⟨h.1, ?_⟩
  rw [cellBoundaryOutflowNumerator_neg]
  change ss.sink cell - ss.source cell = -cellBoundaryOutflowNumerator f cell
  have hb : ss.source cell - ss.sink cell =
      cellBoundaryOutflowNumerator f cell := h.2
  change ss.source cell - ss.sink cell =
    cellBoundaryOutflowNumerator f cell at hb
  omega

/-! ### Shared-face cancellation (local finite Gauss/Stokes step)

The next identities isolate the incidence cancellation needed before summing
cell balances.  Each shared face has one positive-normal coordinate flux;
its contribution to the lower cell is positive and to the upper cell negative.
-/

def xFaceLowerNumerator {m n p : Nat} (f : LayerFlux3 m n p)
    (cell : CubeCell3 m n p) : Int :=
  f.numerator (Sum.inl (cell.1.castSucc, cell.2.1, cell.2.2))

def xFaceUpperNumerator {m n p : Nat} (f : LayerFlux3 m n p)
    (cell : CubeCell3 m n p) : Int :=
  f.numerator (Sum.inl (cell.1.succ, cell.2.1, cell.2.2))

def yFaceLowerNumerator {m n p : Nat} (f : LayerFlux3 m n p)
    (cell : CubeCell3 m n p) : Int :=
  f.numerator (Sum.inr (Sum.inl (cell.1, cell.2.1.castSucc, cell.2.2)))

def yFaceUpperNumerator {m n p : Nat} (f : LayerFlux3 m n p)
    (cell : CubeCell3 m n p) : Int :=
  f.numerator (Sum.inr (Sum.inl (cell.1, cell.2.1.succ, cell.2.2)))

def zFaceLowerNumerator {m n p : Nat} (f : LayerFlux3 m n p)
    (cell : CubeCell3 m n p) : Int :=
  f.numerator (Sum.inr (Sum.inr (cell.1, cell.2.1, cell.2.2.castSucc)))

def zFaceUpperNumerator {m n p : Nat} (f : LayerFlux3 m n p)
    (cell : CubeCell3 m n p) : Int :=
  f.numerator (Sum.inr (Sum.inr (cell.1, cell.2.1, cell.2.2.succ)) )

theorem xFaceUpper_eq_nextLower {m n p : Nat} (f : LayerFlux3 m n p)
    (cell : CubeCell3 m n p) (h : cell.1.val + 1 < m) :
    xFaceUpperNumerator f cell =
      xFaceLowerNumerator f (Block4_1.cellNextX cell h) := by
  unfold xFaceUpperNumerator xFaceLowerNumerator Block4_1.cellNextX
  congr 1

theorem yFaceUpper_eq_nextLower {m n p : Nat} (f : LayerFlux3 m n p)
    (cell : CubeCell3 m n p) (h : cell.2.1.val + 1 < n) :
    yFaceUpperNumerator f cell =
      yFaceLowerNumerator f (Block4_1.cellNextY cell h) := by
  unfold yFaceUpperNumerator yFaceLowerNumerator Block4_1.cellNextY
  congr 1

theorem zFaceUpper_eq_nextLower {m n p : Nat} (f : LayerFlux3 m n p)
    (cell : CubeCell3 m n p) (h : cell.2.2.val + 1 < p) :
    zFaceUpperNumerator f cell =
      zFaceLowerNumerator f (Block4_1.cellNextZ cell h) := by
  unfold zFaceUpperNumerator zFaceLowerNumerator Block4_1.cellNextZ
  congr 1

theorem xInternalFace_cancels {m n p : Nat} (f : LayerFlux3 m n p)
    (cell : CubeCell3 m n p) (h : cell.1.val + 1 < m) :
    xFaceUpperNumerator f cell -
      xFaceLowerNumerator f (Block4_1.cellNextX cell h) = 0 := by
  rw [xFaceUpper_eq_nextLower]
  omega

theorem yInternalFace_cancels {m n p : Nat} (f : LayerFlux3 m n p)
    (cell : CubeCell3 m n p) (h : cell.2.1.val + 1 < n) :
    yFaceUpperNumerator f cell -
      yFaceLowerNumerator f (Block4_1.cellNextY cell h) = 0 := by
  rw [yFaceUpper_eq_nextLower]
  omega

theorem zInternalFace_cancels {m n p : Nat} (f : LayerFlux3 m n p)
    (cell : CubeCell3 m n p) (h : cell.2.2.val + 1 < p) :
    zFaceUpperNumerator f cell -
      zFaceLowerNumerator f (Block4_1.cellNextZ cell h) = 0 := by
  rw [zFaceUpper_eq_nextLower]
  omega

/-- Nested finite sum over all cells of the open rectangular cubical carrier. -/
def sumCubeCellsInt {m n p : Nat} (g : CubeCell3 m n p → Int) : Int :=
  sumFinInt p (fun k => sumFinInt n (fun j =>
    sumFinInt m (fun i => g (i, j, k))))

/-- Sum of local outward numerators over the complete finite box. -/
def totalCellOutflowNumerator {m n p : Nat} (f : LayerFlux3 m n p) : Int :=
  sumCubeCellsInt (cellBoundaryOutflowNumerator f)

/-- The six explicitly oriented outer sides of the complete finite box. -/
def rectangularOuterFluxNumerator {m n p : Nat}
    (f : LayerFlux3 m n p) : Int :=
  (sumFinInt p (fun k => sumFinInt n (fun j =>
    f.numerator (Sum.inl (Fin.last m, j, k)) -
      f.numerator (Sum.inl (0, j, k)))) +
   sumFinInt p (fun k => sumFinInt m (fun i =>
    f.numerator (Sum.inr (Sum.inl (i, Fin.last n, k))) -
      f.numerator (Sum.inr (Sum.inl (i, 0, k))))) +
   sumFinInt n (fun j => sumFinInt m (fun i =>
    f.numerator (Sum.inr (Sum.inr (i, j, Fin.last p))) -
      f.numerator (Sum.inr (Sum.inr (i, j, 0))))) )

/-- Membership as an integer coefficient for finite incidence sums. -/
def selectedInt (selected : Bool) : Int := if selected then 1 else 0

/-- Signed boundary flux of a finite selected line of cells. The recursion
starts with no cells; appending a selected cell adds its upper-minus-lower
face contribution, which changes the old endpoint into the signed interface
coefficient and leaves missing exterior sides explicitly zero. -/
def lineBoundaryFlux : (n : Nat) → (Fin n → Bool) →
    (Fin (n + 1) → Int) → Int
  | 0, _, _ => 0
  | n + 1, selected, faceFlux =>
      lineBoundaryFlux n (fun cell => selected cell.castSucc)
        (fun face => faceFlux face.castSucc) +
        selectedInt (selected (Fin.last n)) *
          (faceFlux (Fin.last (n + 1)) - faceFlux (Fin.last n).castSucc)

/-- One-dimensional finite Gauss/Stokes summation for an arbitrary selected
finite line: the sum of selected cell outflows is its signed exposed-face flux. -/
theorem sumLineOutflow_eq_boundaryFlux {n : Nat} (selected : Fin n → Bool)
    (faceFlux : Fin (n + 1) → Int) :
    sumFinInt n (fun cell => selectedInt (selected cell) *
      (faceFlux cell.succ - faceFlux cell.castSucc)) =
    lineBoundaryFlux n selected faceFlux := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hrec := ih (fun cell => selected cell.castSucc)
        (fun face => faceFlux face.castSucc)
      have hrec' :
          sumFinInt n (fun cell => selectedInt (selected cell.castSucc) *
            (faceFlux cell.castSucc.succ - faceFlux cell.castSucc.castSucc)) =
          lineBoundaryFlux n (fun cell => selected cell.castSucc)
            (fun face => faceFlux face.castSucc) := by
        simpa using hrec
      simp only [sumFinInt, lineBoundaryFlux]
      rw [hrec']
      have hlast : (Fin.last n).succ = Fin.last (n + 1) := by
        apply Fin.ext
        rfl
      rw [hlast]
      omega

/-- Sum of local outward numerators over exactly the selected cells. -/
def subgridOutflowNumerator {m n p : Nat} (S : Subgrid m n p)
    (f : LayerFlux3 m n p) : Int :=
  sumCubeCellsInt (fun cell =>
    selectedInt (S.cells cell) * cellBoundaryOutflowNumerator f cell)

/-- Explicit signed boundary-flux sum for an arbitrary selected finite subgrid.
It is the sum of the three coordinate-line boundaries; each line boundary uses
the finite selected-cell mask and has no implicit exterior cells. -/
def subgridBoundaryFluxNumerator {m n p : Nat} (S : Subgrid m n p)
    (f : LayerFlux3 m n p) : Int :=
  (sumFinInt p (fun k => sumFinInt n (fun j =>
    lineBoundaryFlux m (fun i => S.cells (i, j, k))
      (fun face => f.numerator (Sum.inl (face, j, k))))) +
   sumFinInt p (fun k => sumFinInt m (fun i =>
    lineBoundaryFlux n (fun j => S.cells (i, j, k))
      (fun face => f.numerator (Sum.inr (Sum.inl (i, face, k)))))) +
   sumFinInt n (fun j => sumFinInt m (fun i =>
    lineBoundaryFlux p (fun k => S.cells (i, j, k))
      (fun face => f.numerator (Sum.inr (Sum.inr (i, j, face)))))) )

private theorem sumFinInt_congr_local {N : Nat} {f g : Fin N → Int}
    (h : ∀ i, f i = g i) : sumFinInt N f = sumFinInt N g := by
  induction N with
  | zero => rfl
  | succ N ih => simp [sumFinInt, ih, h]


private theorem sumCubeCellsInt_add {m n p : Nat}
    (g h : CubeCell3 m n p → Int) :
    sumCubeCellsInt (fun cell => g cell + h cell) =
      sumCubeCellsInt g + sumCubeCellsInt h := by
  simp [sumCubeCellsInt, sumFinInt_add]


private theorem subgridX_stokes {m n p : Nat} (S : Subgrid m n p)
    (f : LayerFlux3 m n p) :
    sumCubeCellsInt (fun cell => selectedInt (S.cells cell) *
      (xFaceUpperNumerator f cell - xFaceLowerNumerator f cell)) =
    sumFinInt p (fun k => sumFinInt n (fun j =>
      lineBoundaryFlux m (fun i => S.cells (i, j, k))
        (fun face => f.numerator (Sum.inl (face, j, k))))) := by
  unfold sumCubeCellsInt
  apply sumFinInt_congr_local
  intro k
  apply sumFinInt_congr_local
  intro j
  exact sumLineOutflow_eq_boundaryFlux (fun i => S.cells (i, j, k))
    (fun face => f.numerator (Sum.inl (face, j, k)))

private theorem subgridY_stokes {m n p : Nat} (S : Subgrid m n p)
    (f : LayerFlux3 m n p) :
    sumCubeCellsInt (fun cell => selectedInt (S.cells cell) *
      (yFaceUpperNumerator f cell - yFaceLowerNumerator f cell)) =
    sumFinInt p (fun k => sumFinInt m (fun i =>
      lineBoundaryFlux n (fun j => S.cells (i, j, k))
        (fun face => f.numerator (Sum.inr (Sum.inl (i, face, k)))))) := by
  unfold sumCubeCellsInt
  apply sumFinInt_congr_local
  intro k
  calc
    _ = sumFinInt m (fun i => sumFinInt n (fun j =>
        selectedInt (S.cells (i, j, k)) *
          (yFaceUpperNumerator f (i, j, k) - yFaceLowerNumerator f (i, j, k)))) :=
      sumFinInt_swap n m (fun j i =>
        selectedInt (S.cells (i, j, k)) *
          (yFaceUpperNumerator f (i, j, k) - yFaceLowerNumerator f (i, j, k)))
    _ = sumFinInt m (fun i =>
        lineBoundaryFlux n (fun j => S.cells (i, j, k))
          (fun face => f.numerator (Sum.inr (Sum.inl (i, face, k))))) := by
      apply sumFinInt_congr_local
      intro i
      simpa [yFaceUpperNumerator, yFaceLowerNumerator] using
        (sumLineOutflow_eq_boundaryFlux (fun j => S.cells (i, j, k))
          (fun face => f.numerator (Sum.inr (Sum.inl (i, face, k)))) )

private theorem subgridZ_stokes {m n p : Nat} (S : Subgrid m n p)
    (f : LayerFlux3 m n p) :
    sumCubeCellsInt (fun cell => selectedInt (S.cells cell) *
      (zFaceUpperNumerator f cell - zFaceLowerNumerator f cell)) =
    sumFinInt n (fun j => sumFinInt m (fun i =>
      lineBoundaryFlux p (fun k => S.cells (i, j, k))
        (fun face => f.numerator (Sum.inr (Sum.inr (i, j, face)))))) := by
  unfold sumCubeCellsInt
  calc
    _ = sumFinInt n (fun j => sumFinInt p (fun k => sumFinInt m (fun i =>
        selectedInt (S.cells (i, j, k)) *
          (zFaceUpperNumerator f (i, j, k) - zFaceLowerNumerator f (i, j, k)))) ) := by
      exact sumFinInt_swap p n (fun k j => sumFinInt m (fun i =>
        selectedInt (S.cells (i, j, k)) *
          (zFaceUpperNumerator f (i, j, k) - zFaceLowerNumerator f (i, j, k))))
    _ = sumFinInt n (fun j => sumFinInt m (fun i => sumFinInt p (fun k =>
        selectedInt (S.cells (i, j, k)) *
          (zFaceUpperNumerator f (i, j, k) - zFaceLowerNumerator f (i, j, k)))) ) := by
      apply sumFinInt_congr_local
      intro j
      exact sumFinInt_swap p m (fun k i =>
        selectedInt (S.cells (i, j, k)) *
          (zFaceUpperNumerator f (i, j, k) - zFaceLowerNumerator f (i, j, k)))
    _ = sumFinInt n (fun j => sumFinInt m (fun i =>
        lineBoundaryFlux p (fun k => S.cells (i, j, k))
          (fun face => f.numerator (Sum.inr (Sum.inr (i, j, face)))))) := by
      apply sumFinInt_congr_local
      intro j
      apply sumFinInt_congr_local
      intro i
      simpa [zFaceUpperNumerator, zFaceLowerNumerator] using
        (sumLineOutflow_eq_boundaryFlux (fun k => S.cells (i, j, k))
          (fun face => f.numerator (Sum.inr (Sum.inr (i, j, face)))) )

/-- Exact discrete Gauss/Stokes balance for every finite selected subgrid. The
interior face terms cancel, leaving the explicit axis-line boundary flux. -/
theorem subgrid_gauss_stokes {m n p : Nat} (S : Subgrid m n p)
    (f : LayerFlux3 m n p) :
    subgridOutflowNumerator S f = subgridBoundaryFluxNumerator S f := by
  have hdecomp : (fun cell => selectedInt (S.cells cell) *
      cellBoundaryOutflowNumerator f cell) = fun cell =>
      (selectedInt (S.cells cell) *
        (xFaceUpperNumerator f cell - xFaceLowerNumerator f cell)) +
      (selectedInt (S.cells cell) *
        (yFaceUpperNumerator f cell - yFaceLowerNumerator f cell)) +
      (selectedInt (S.cells cell) *
        (zFaceUpperNumerator f cell - zFaceLowerNumerator f cell)) := by
    funext cell
    rcases cell with ⟨i, j, k⟩
    simp [selectedInt, cellBoundaryOutflowNumerator, xFaceUpperNumerator,
      xFaceLowerNumerator, yFaceUpperNumerator, yFaceLowerNumerator,
      zFaceUpperNumerator, zFaceLowerNumerator, Int.mul_add, Int.mul_sub]
    omega
  unfold subgridOutflowNumerator
  rw [hdecomp, sumCubeCellsInt_add, sumCubeCellsInt_add]
  unfold subgridBoundaryFluxNumerator
  rw [subgridX_stokes, subgridY_stokes, subgridZ_stokes]

/-- Rational form of the arbitrary-subgrid Gauss/Stokes identity using the
flux cochain's single common positive denominator. -/
def subgridOutflowValue {m n p : Nat} (S : Subgrid m n p)
    (f : LayerFlux3 m n p) : QFrac :=
  ⟨subgridOutflowNumerator S f, f.denominator⟩

def subgridBoundaryFluxValue {m n p : Nat} (S : Subgrid m n p)
    (f : LayerFlux3 m n p) : QFrac :=
  ⟨subgridBoundaryFluxNumerator S f, f.denominator⟩

theorem subgrid_gauss_stokes_qfrac {m n p : Nat} (S : Subgrid m n p)
    (f : LayerFlux3 m n p) :
    subgridOutflowValue S f = subgridBoundaryFluxValue S f := by
  unfold subgridOutflowValue subgridBoundaryFluxValue
  rw [subgrid_gauss_stokes]

private theorem sumBoxXFaces {m n p : Nat} (f : LayerFlux3 m n p) :
    sumFinInt p (fun k => sumFinInt n (fun j =>
      sumFinInt m (fun i =>
        f.numerator (Sum.inl (i.succ, j, k)) -
          f.numerator (Sum.inl (i.castSucc, j, k))))) =
    sumFinInt p (fun k => sumFinInt n (fun j =>
      f.numerator (Sum.inl (Fin.last m, j, k)) -
        f.numerator (Sum.inl (0, j, k)))) := by
  apply sumFinInt_congr_local
  intro k
  apply sumFinInt_congr_local
  intro j
  exact sumFinInt_successor_sub_castSucc m
    (fun face => f.numerator (Sum.inl (face, j, k)))

private theorem sumBoxYFaces {m n p : Nat} (f : LayerFlux3 m n p) :
    sumFinInt p (fun k => sumFinInt n (fun j =>
      sumFinInt m (fun i =>
        f.numerator (Sum.inr (Sum.inl (i, j.succ, k))) -
          f.numerator (Sum.inr (Sum.inl (i, j.castSucc, k))))) ) =
    sumFinInt p (fun k => sumFinInt m (fun i =>
      f.numerator (Sum.inr (Sum.inl (i, Fin.last n, k))) -
        f.numerator (Sum.inr (Sum.inl (i, 0, k))))) := by
  apply sumFinInt_congr_local
  intro k
  calc
    _ = sumFinInt m (fun i => sumFinInt n (fun j =>
        f.numerator (Sum.inr (Sum.inl (i, j.succ, k))) -
          f.numerator (Sum.inr (Sum.inl (i, j.castSucc, k))))) :=
      sumFinInt_swap n m (fun j i =>
        f.numerator (Sum.inr (Sum.inl (i, j.succ, k))) -
          f.numerator (Sum.inr (Sum.inl (i, j.castSucc, k))))
    _ = sumFinInt m (fun i =>
        f.numerator (Sum.inr (Sum.inl (i, Fin.last n, k))) -
          f.numerator (Sum.inr (Sum.inl (i, 0, k)))) := by
      apply sumFinInt_congr_local
      intro i
      exact sumFinInt_successor_sub_castSucc n
        (fun face => f.numerator (Sum.inr (Sum.inl (i, face, k))))

private theorem sumBoxZFaces {m n p : Nat} (f : LayerFlux3 m n p) :
    sumFinInt p (fun k => sumFinInt n (fun j =>
      sumFinInt m (fun i =>
        f.numerator (Sum.inr (Sum.inr (i, j, k.succ))) -
          f.numerator (Sum.inr (Sum.inr (i, j, k.castSucc))))) ) =
    sumFinInt n (fun j => sumFinInt m (fun i =>
      f.numerator (Sum.inr (Sum.inr (i, j, Fin.last p))) -
        f.numerator (Sum.inr (Sum.inr (i, j, 0))))) := by
  calc
    _ = sumFinInt n (fun j => sumFinInt p (fun k =>
        sumFinInt m (fun i =>
          f.numerator (Sum.inr (Sum.inr (i, j, k.succ))) -
            f.numerator (Sum.inr (Sum.inr (i, j, k.castSucc))))) ) := by
      exact sumFinInt_swap p n (fun k j => sumFinInt m (fun i =>
        f.numerator (Sum.inr (Sum.inr (i, j, k.succ))) -
          f.numerator (Sum.inr (Sum.inr (i, j, k.castSucc)))))
    _ = sumFinInt n (fun j => sumFinInt m (fun i =>
        sumFinInt p (fun k =>
          f.numerator (Sum.inr (Sum.inr (i, j, k.succ))) -
            f.numerator (Sum.inr (Sum.inr (i, j, k.castSucc))))) ) := by
      apply sumFinInt_congr_local
      intro j
      exact sumFinInt_swap p m (fun k i =>
        f.numerator (Sum.inr (Sum.inr (i, j, k.succ))) -
          f.numerator (Sum.inr (Sum.inr (i, j, k.castSucc))))
    _ = sumFinInt n (fun j => sumFinInt m (fun i =>
        f.numerator (Sum.inr (Sum.inr (i, j, Fin.last p))) -
          f.numerator (Sum.inr (Sum.inr (i, j, 0))))) := by
      apply sumFinInt_congr_local
      intro j
      apply sumFinInt_congr_local
      intro i
      exact sumFinInt_successor_sub_castSucc p
        (fun face => f.numerator (Sum.inr (Sum.inr (i, j, face))))

private theorem sumCubeCellsInt_sub {m n p : Nat}
    (g h : CubeCell3 m n p → Int) :
    sumCubeCellsInt (fun cell => g cell - h cell) =
      sumCubeCellsInt g - sumCubeCellsInt h := by
  simp [sumCubeCellsInt, sumFinInt_sub]

private theorem sumCubeCellsInt_congr {m n p : Nat}
    {g h : CubeCell3 m n p → Int} (heq : ∀ cell, g cell = h cell) :
    sumCubeCellsInt g = sumCubeCellsInt h := by
  unfold sumCubeCellsInt
  apply sumFinInt_congr_local
  intro k
  apply sumFinInt_congr_local
  intro j
  apply sumFinInt_congr_local
  intro i
  exact heq (i, j, k)

/-- Source-minus-sink balances summed only over selected cells equal the
explicit boundary flux of that subgrid. Local balances are required only on
the selected support. -/
theorem subgrid_source_sink_balance {m n p : Nat}
    (S : Subgrid m n p) (f : LayerFlux3 m n p)
    (ss : LocalSourceSink m n p)
    (hbal : ∀ cell, S.cells cell = true → LocalCellBalance f ss cell) :
    sumCubeCellsInt (fun cell => selectedInt (S.cells cell) * ss.source cell) -
      sumCubeCellsInt (fun cell => selectedInt (S.cells cell) * ss.sink cell) =
      subgridBoundaryFluxNumerator S f := by
  have hlocal : sumCubeCellsInt (fun cell =>
      selectedInt (S.cells cell) * (ss.source cell - ss.sink cell)) =
      subgridOutflowNumerator S f := by
    unfold subgridOutflowNumerator
    apply sumCubeCellsInt_congr
    intro cell
    cases hcell : S.cells cell with
    | false => simp [selectedInt, hcell]
    | true =>
      have hb := (hbal cell hcell).2
      simp [selectedInt, hcell, hb]
  rw [← sumCubeCellsInt_sub]
  calc
    _ = sumCubeCellsInt (fun cell =>
        selectedInt (S.cells cell) * (ss.source cell - ss.sink cell)) := by
      apply sumCubeCellsInt_congr
      intro cell
      simp [Int.mul_sub]
    _ = subgridOutflowNumerator S f := hlocal
    _ = subgridBoundaryFluxNumerator S f := subgrid_gauss_stokes S f

/-- Global finite Gauss/Stokes identity on the complete open rectangular box.
The three axis-wise finite sums telescope, leaving exactly the six explicit
outer coordinate faces. -/
theorem rectangular_gauss_stokes {m n p : Nat} (f : LayerFlux3 m n p) :
    totalCellOutflowNumerator f = rectangularOuterFluxNumerator f := by
  have hdecomp : cellBoundaryOutflowNumerator f = fun cell =>
      (xFaceUpperNumerator f cell - xFaceLowerNumerator f cell) +
      (yFaceUpperNumerator f cell - yFaceLowerNumerator f cell) +
      (zFaceUpperNumerator f cell - zFaceLowerNumerator f cell) := by
    funext cell
    rcases cell with ⟨i, j, k⟩
    simp [cellBoundaryOutflowNumerator, xFaceUpperNumerator, xFaceLowerNumerator,
      yFaceUpperNumerator, yFaceLowerNumerator, zFaceUpperNumerator,
      zFaceLowerNumerator]
    omega
  rw [totalCellOutflowNumerator, hdecomp, sumCubeCellsInt_add, sumCubeCellsInt_add]
  unfold sumCubeCellsInt rectangularOuterFluxNumerator
  simp only [xFaceUpperNumerator, xFaceLowerNumerator, yFaceUpperNumerator,
    yFaceLowerNumerator, zFaceUpperNumerator, zFaceLowerNumerator]
  rw [sumBoxXFaces, sumBoxYFaces, sumBoxZFaces]

/-- Rational value of the sum of all local outward cell fluxes, retaining the
single positive denominator carried by the face cochain. -/
def totalCellOutflowValue {m n p : Nat} (f : LayerFlux3 m n p) : QFrac :=
  ⟨totalCellOutflowNumerator f, f.denominator⟩

/-- Rational value of the explicit six-sided outer flux. -/
def rectangularOuterFluxValue {m n p : Nat} (f : LayerFlux3 m n p) : QFrac :=
  ⟨rectangularOuterFluxNumerator f, f.denominator⟩

theorem rectangular_gauss_stokes_qfrac {m n p : Nat}
    (f : LayerFlux3 m n p) :
    totalCellOutflowValue f = rectangularOuterFluxValue f := by
  unfold totalCellOutflowValue rectangularOuterFluxValue
  rw [rectangular_gauss_stokes]

/-- Summing all local source-minus-sink balances over the complete finite box
gives the explicit six-sided outer flux. -/
theorem rectangular_source_sink_balance {m n p : Nat}
    (f : LayerFlux3 m n p) (ss : LocalSourceSink m n p)
    (hbal : ∀ cell, LocalCellBalance f ss cell) :
    sumCubeCellsInt ss.source - sumCubeCellsInt ss.sink =
      rectangularOuterFluxNumerator f := by
  have hlocal : sumCubeCellsInt (fun cell => ss.source cell - ss.sink cell) =
      totalCellOutflowNumerator f := by
    calc
      _ = sumCubeCellsInt (cellBoundaryOutflowNumerator f) :=
        sumCubeCellsInt_congr (fun cell => (hbal cell).2)
      _ = totalCellOutflowNumerator f := rfl
  rw [← sumCubeCellsInt_sub]
  rw [hlocal, rectangular_gauss_stokes]

/-! ### C12 action on finite flux configurations -/

/-- The twelve flux axes are exactly the verified Block-4.0 C12 generators. -/
abbrev C12Axis := Block4_0.Generator

/-- Addition in the finite cyclic carrier, represented by residues in `Fin 12`. -/
def c12Add (a b : C12Axis) : C12Axis :=
  ⟨(a.val + b.val) % 12, Nat.mod_lt _ (by decide)⟩

def c12Zero : C12Axis := ⟨0, by decide⟩

def c12Neg (a : C12Axis) : C12Axis :=
  ⟨(12 - a.val) % 12, Nat.mod_lt _ (by decide)⟩

theorem c12Add_assoc (a b c : C12Axis) :
    c12Add (c12Add a b) c = c12Add a (c12Add b c) := by
  apply Fin.ext
  simp [c12Add]
  omega

theorem c12Add_zero_right (a : C12Axis) : c12Add a c12Zero = a := by
  apply Fin.ext
  simp [c12Add, c12Zero]
  omega

theorem c12Add_inverse_right (a : C12Axis) : c12Add a (c12Neg a) = c12Zero := by
  apply Fin.ext
  simp [c12Add, c12Neg, c12Zero]

theorem c12Add_comm (a b : C12Axis) : c12Add a b = c12Add b a := by
  apply Fin.ext
  simp [c12Add, Nat.add_comm]

theorem c12Add_zero_left (a : C12Axis) : c12Add c12Zero a = a := by
  rw [c12Add_comm]
  exact c12Add_zero_right a

def c12Step : C12Axis := Block3_7.nextGenerator 0

/-- The positively oriented first step is the corresponding verified signed
Block-4.0 generator. -/
def c12SignedStep : Block4_0.SignedGenerator := ⟨c12Step, true⟩

theorem c12SignedStep_generator : c12SignedStep.generator = c12Step := rfl

theorem c12Add_step (g : C12Axis) : c12Add g c12Step = Block3_7.nextGenerator g := by
  apply Fin.ext
  simp [c12Add, c12Step, Block3_7.nextGenerator]

/-- A C12 configuration stores one finite subgrid and one face-flux cochain
for each of the twelve verified generator axes. -/
structure C12FluxConfiguration (m n p : Nat) where
  subgrid : C12Axis → Subgrid m n p
  flux : C12Axis → LayerFlux3 m n p

/-- Pull back all twelve axis slots by a cyclic generator displacement. The
spatial cubical carrier and its explicit finite boundary remain fixed. -/
def c12Rotate {m n p : Nat} (r : C12Axis)
    (configuration : C12FluxConfiguration m n p) : C12FluxConfiguration m n p :=
  ⟨fun g => configuration.subgrid (c12Add g r),
   fun g => configuration.flux (c12Add g r)⟩

theorem c12Rotate_zero {m n p : Nat} (configuration : C12FluxConfiguration m n p) :
    c12Rotate c12Zero configuration = configuration := by
  cases configuration with
  | mk subgrid flux =>
      simp [c12Rotate, c12Add_zero_right]

theorem c12Rotate_compose {m n p : Nat} (r s : C12Axis)
    (configuration : C12FluxConfiguration m n p) :
    c12Rotate r (c12Rotate s configuration) =
      c12Rotate (c12Add r s) configuration := by
  cases configuration with
  | mk subgrid flux =>
      simp [c12Rotate, c12Add_assoc]

theorem c12Rotate_inverse {m n p : Nat} (r : C12Axis)
    (configuration : C12FluxConfiguration m n p) :
    c12Rotate (c12Neg r) (c12Rotate r configuration) = configuration := by
  rw [c12Rotate_compose]
  have hinv : c12Add (c12Neg r) r = c12Zero := by
    rw [c12Add_comm]
    exact c12Add_inverse_right r
  rw [hinv]
  exact c12Rotate_zero configuration

theorem c12Rotate_generator_step {m n p : Nat}
    (configuration : C12FluxConfiguration m n p) (g : C12Axis) :
    (c12Rotate c12Step configuration).flux g =
      configuration.flux (Block3_7.nextGenerator g) := by
  simp [c12Rotate, c12Add_step]

def c12LocalOutflow {m n p : Nat}
    (configuration : C12FluxConfiguration m n p) (g : C12Axis) : Int :=
  subgridOutflowNumerator (configuration.subgrid g) (configuration.flux g)

def c12LocalBoundaryFlux {m n p : Nat}
    (configuration : C12FluxConfiguration m n p) (g : C12Axis) : Int :=
  subgridBoundaryFluxNumerator (configuration.subgrid g) (configuration.flux g)

theorem c12Rotate_outflow_covariant {m n p : Nat} (r g : C12Axis)
    (configuration : C12FluxConfiguration m n p) :
    c12LocalOutflow (c12Rotate r configuration) g =
      c12LocalOutflow configuration (c12Add g r) := rfl

theorem c12Rotate_boundary_covariant {m n p : Nat} (r g : C12Axis)
    (configuration : C12FluxConfiguration m n p) :
    c12LocalBoundaryFlux (c12Rotate r configuration) g =
      c12LocalBoundaryFlux configuration (c12Add g r) := rfl

theorem c12Rotate_gauss_compatible {m n p : Nat} (r g : C12Axis)
    (configuration : C12FluxConfiguration m n p) :
    c12LocalOutflow (c12Rotate r configuration) g =
      c12LocalBoundaryFlux (c12Rotate r configuration) g := by
  exact subgrid_gauss_stokes
    (configuration.subgrid (c12Add g r)) (configuration.flux (c12Add g r))

private def c12ShiftBy (k : Nat) (i : C12Axis) : C12Axis :=
  ⟨(i.val + k) % 12, Nat.mod_lt _ (by decide)⟩

private theorem c12Shift_add_one (k : Nat) (i : C12Axis) :
    c12ShiftBy (k + 1) i = c12ShiftBy k (Block3_7.nextGenerator i) := by
  apply Fin.ext
  simp [c12ShiftBy, Block3_7.nextGenerator]
  omega

private theorem c12Shift_add_one_right (k : Nat) (i : C12Axis) :
    c12ShiftBy (k + 1) i = c12ShiftBy k (Block3_7.nextGenerator i) :=
  c12Shift_add_one k i

private theorem c12SumShift (k : Nat) (f : C12Axis → Int) :
    sumFinInt 12 (fun i => f (c12ShiftBy k i)) = sumFinInt 12 f := by
  induction k with
  | zero =>
      apply sumFinInt_congr_local
      intro i
      congr 1
      apply Fin.ext
      simp [c12ShiftBy]
      omega
  | succ k ih =>
      calc
        sumFinInt 12 (fun i => f (c12ShiftBy (k + 1) i)) =
            sumFinInt 12 (fun i => f (c12ShiftBy k (Block3_7.nextGenerator i))) := by
          apply sumFinInt_congr_local
          intro i
          rw [c12Shift_add_one]
        _ = sumFinInt 12 (fun i => f (c12ShiftBy k i)) := by
          simpa [Block3_7.nextGenerator, finSuccMod] using
            (sumFinInt_finSuccMod_shift 11 (fun i => f (c12ShiftBy k i)))
        _ = sumFinInt 12 f := ih

def c12TotalOutflow {m n p : Nat}
    (configuration : C12FluxConfiguration m n p) : Int :=
  sumFinInt 12 (fun g => c12LocalOutflow configuration g)

def c12TotalBoundaryFlux {m n p : Nat}
    (configuration : C12FluxConfiguration m n p) : Int :=
  sumFinInt 12 (fun g => c12LocalBoundaryFlux configuration g)

theorem c12Rotate_total_outflow_invariant {m n p : Nat}
    (r : C12Axis) (configuration : C12FluxConfiguration m n p) :
    c12TotalOutflow (c12Rotate r configuration) =
      c12TotalOutflow configuration := by
  unfold c12TotalOutflow
  have hpoint : ∀ g, c12LocalOutflow (c12Rotate r configuration) g =
      c12LocalOutflow configuration (c12ShiftBy r.val g) := by
    intro g
    have hidx : c12Add g r = c12ShiftBy r.val g := by
      apply Fin.ext
      simp [c12ShiftBy, c12Add, Nat.add_comm]
    simp [c12LocalOutflow, c12Rotate, hidx]
  rw [sumFinInt_congr_local hpoint]
  exact c12SumShift r.val (c12LocalOutflow configuration)

theorem c12Rotate_total_boundary_invariant {m n p : Nat}
    (r : C12Axis) (configuration : C12FluxConfiguration m n p) :
    c12TotalBoundaryFlux (c12Rotate r configuration) =
      c12TotalBoundaryFlux configuration := by
  unfold c12TotalBoundaryFlux
  have hpoint : ∀ g, c12LocalBoundaryFlux (c12Rotate r configuration) g =
      c12LocalBoundaryFlux configuration (c12ShiftBy r.val g) := by
    intro g
    have hidx : c12Add g r = c12ShiftBy r.val g := by
      apply Fin.ext
      simp [c12ShiftBy, c12Add, Nat.add_comm]
    simp [c12LocalBoundaryFlux, c12Rotate, hidx]
  rw [sumFinInt_congr_local hpoint]
  exact c12SumShift r.val (c12LocalBoundaryFlux configuration)

theorem c12Rotate_total_gauss_compatible {m n p : Nat}
    (r : C12Axis) (configuration : C12FluxConfiguration m n p) :
    c12TotalOutflow (c12Rotate r configuration) =
      c12TotalBoundaryFlux (c12Rotate r configuration) := by
  unfold c12TotalOutflow c12TotalBoundaryFlux
  apply sumFinInt_congr_local
  intro g
  exact c12Rotate_gauss_compatible r g configuration


end Block4_2
