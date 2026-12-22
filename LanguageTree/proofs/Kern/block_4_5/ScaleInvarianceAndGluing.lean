import block_4_2.FluxCoupling
import block_4_4.RationalHarmonics

namespace Block4_5

open GeometryGrammarV01

/-- A positive rational subdivision factor. Positivity is certified by its
positive numerator; its denominator is positive by the `QFrac` carrier. -/
structure ScaleGaugeQ where
  factor : QFrac
  numerator_positive : 0 < factor.numerator
  deriving Repr

/-- Exact multiplication of an unreduced rational pair by a scale factor. -/
def scaleQFrac (s : ScaleGaugeQ) (x : QFrac) : QFrac :=
  qfracMul s.factor x

theorem scaleQFrac_num (s : ScaleGaugeQ) (x : QFrac) :
    (scaleQFrac s x).numerator = s.factor.numerator * x.numerator := rfl

theorem scaleQFrac_den (s : ScaleGaugeQ) (x : QFrac) :
    (scaleQFrac s x).denominator.val =
      s.factor.denominator.val * x.denominator.val := rfl

/-- Cross-multiplied equality of the dimensionless ratios `x/y` and `x'/y'`.
No division or field instance is assumed. -/
def SameDimensionlessRatio (x y x' y' : QFrac) : Prop :=
  x.numerator * Int.ofNat y.denominator.val *
      (Int.ofNat x'.denominator.val * y'.numerator) =
    x'.numerator * Int.ofNat y'.denominator.val *
      (Int.ofNat x.denominator.val * y.numerator)

/-- Uniform positive scaling leaves a cross-multiplied ratio unchanged. -/
theorem scale_preserves_dimensionless_ratio (s : ScaleGaugeQ)
    (x y : QFrac) :
    SameDimensionlessRatio x y (scaleQFrac s x) (scaleQFrac s y) := by
  cases s.factor with
  | mk sn sd =>
    cases x with
    | mk xn xd =>
      cases y with
      | mk yn yd =>
        simp [SameDimensionlessRatio, scaleQFrac, qfracMul,
          Int.ofNat_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

/-- Sign and zero data for the rational coordinate are preserved by a positive
scale factor. These are the numerator-level chiral parity invariants. -/
theorem scaleQFrac_signs (s : ScaleGaugeQ) (x : QFrac) :
    ((scaleQFrac s x).numerator < 0 ↔ x.numerator < 0) ∧
    ((scaleQFrac s x).numerator = 0 ↔ x.numerator = 0) ∧
    (0 < (scaleQFrac s x).numerator ↔ 0 < x.numerator) := by
  simp only [scaleQFrac_num]
  have hs : 0 < s.factor.numerator := s.numerator_positive
  constructor
  · constructor
    · intro h
      by_cases hx : x.numerator < 0
      · exact hx
      · have hx' : 0 ≤ x.numerator := by omega
        have hs0 : 0 ≤ s.factor.numerator := by omega
        have hn : 0 ≤ s.factor.numerator * x.numerator :=
          Int.mul_nonneg hs0 hx'
        omega
    · intro h
      exact Int.mul_neg_of_pos_of_neg hs h
  constructor
  · constructor
    · intro h
      rcases Int.mul_eq_zero.mp h with hs0 | hx0
      · omega
      · exact hx0
    · intro h
      simp [h]
  · constructor
    · intro h
      by_cases hx : 0 < x.numerator
      · exact hx
      · by_cases hx0 : x.numerator = 0
        · simp [hx0] at h
        · have hxneg : x.numerator < 0 := by omega
          have hn : s.factor.numerator * x.numerator < 0 :=
            Int.mul_neg_of_pos_of_neg hs hxneg
          omega
    · intro h
      exact Int.mul_pos hs h

/-- The B4.3 wing frame is scaled by multiplying its numerators and its common
denominator. Thus its rational coordinates are covariant, while swap parity
remains an exact symmetry. -/
def scaleWingFrame (s : ScaleGaugeQ) (w : Block4_3.WingFrameQ) :
    Block4_3.WingFrameQ :=
  { denominator :=
      ⟨s.factor.denominator.val * w.denominator.val,
        Nat.mul_pos s.factor.denominator.property w.denominator.property⟩
    centerNumerator := s.factor.numerator * w.centerNumerator
    leftNumerator := s.factor.numerator * w.leftNumerator
    rightNumerator := s.factor.numerator * w.rightNumerator }

theorem scaleWingFrame_swap (s : ScaleGaugeQ) (w : Block4_3.WingFrameQ) :
    scaleWingFrame s (Block4_3.wingSwap w) =
      Block4_3.wingSwap (scaleWingFrame s w) := by
  cases w
  rfl

theorem scaleWingFrame_plus_signs (s : ScaleGaugeQ)
    (w : Block4_3.WingFrameQ) :
    (((scaleWingFrame s w).leftNumerator +
      (scaleWingFrame s w).rightNumerator) < 0 ↔
        w.leftNumerator + w.rightNumerator < 0) ∧
    (((scaleWingFrame s w).leftNumerator +
      (scaleWingFrame s w).rightNumerator) = 0 ↔
        w.leftNumerator + w.rightNumerator = 0) ∧
    (0 < (scaleWingFrame s w).leftNumerator +
      (scaleWingFrame s w).rightNumerator ↔
        0 < w.leftNumerator + w.rightNumerator) := by
  have h := scaleQFrac_signs s
    (⟨w.leftNumerator + w.rightNumerator, w.denominator⟩ : QFrac)
  simpa [scaleQFrac, qfracMul, scaleWingFrame, Int.mul_add] using h

theorem scaleWingFrame_minus_signs (s : ScaleGaugeQ)
    (w : Block4_3.WingFrameQ) :
    (((scaleWingFrame s w).leftNumerator -
      (scaleWingFrame s w).rightNumerator) < 0 ↔
        w.leftNumerator - w.rightNumerator < 0) ∧
    (((scaleWingFrame s w).leftNumerator -
      (scaleWingFrame s w).rightNumerator) = 0 ↔
        w.leftNumerator - w.rightNumerator = 0) ∧
    (0 < (scaleWingFrame s w).leftNumerator -
      (scaleWingFrame s w).rightNumerator ↔
        0 < w.leftNumerator - w.rightNumerator) := by
  have h := scaleQFrac_signs s
    (⟨w.leftNumerator - w.rightNumerator, w.denominator⟩ : QFrac)
  simpa [scaleQFrac, qfracMul, scaleWingFrame, Int.mul_sub] using h

/-- Product data keeps the discrete segment and fiber while scaling rational
coordinates, flux, and the wing frame. -/
structure ScaleObservable where
  index : Block4_4.HarmonicProductIndex
  coordinate : QFrac
  flux : QFrac

def scaleObservable (s : ScaleGaugeQ) (x : ScaleObservable) : ScaleObservable :=
  { index :=
      { segment := x.index.segment
        fiber := x.index.fiber
        wings := scaleWingFrame s x.index.wings }
    coordinate := scaleQFrac s x.coordinate
    flux := scaleQFrac s x.flux }

theorem scale_segment_period_invariant (s : ScaleGaugeQ) (x : ScaleObservable) :
    Block4_3.additiveOrder12 (scaleObservable s x).index.segment =
      Block4_3.additiveOrder12 x.index.segment := rfl

theorem scale_fiber_invariant (s : ScaleGaugeQ) (x : ScaleObservable) :
    (scaleObservable s x).index.fiber = x.index.fiber := rfl

theorem scale_wing_swap_equivariant (s : ScaleGaugeQ) (x : ScaleObservable) :
    scaleWingFrame s (Block4_3.wingSwap x.index.wings) =
      Block4_3.wingSwap (scaleWingFrame s x.index.wings) :=
  scaleWingFrame_swap s x.index.wings

/-- Scaling a B4.2 layer-flux cochain multiplies each represented value by the
same exact rational factor and retains a single positive common denominator. -/
def scaleLayerFlux {m n p : Nat} (s : ScaleGaugeQ)
    (f : Block4_2.LayerFlux3 m n p) : Block4_2.LayerFlux3 m n p :=
  ⟨⟨s.factor.denominator.val * f.denominator.val,
      Nat.mul_pos s.factor.denominator.property f.denominator.property⟩,
    fun face => s.factor.numerator * f.numerator face⟩

theorem scaleLayerFlux_value {m n p : Nat} (s : ScaleGaugeQ)
    (f : Block4_2.LayerFlux3 m n p) (face : Block4_2.CubeFace3 m n p) :
    Block4_2.fluxValue (scaleLayerFlux s f) face =
      scaleQFrac s (Block4_2.fluxValue f face) := rfl

/-- The finite B4.2 Gauss/Stokes balance remains exact after a common positive
rational rescaling of every face flux. -/
theorem scale_subgrid_gauss_stokes {m n p : Nat}
    (s : ScaleGaugeQ) (S : Block4_2.Subgrid m n p)
    (f : Block4_2.LayerFlux3 m n p) :
    Block4_2.subgridOutflowValue S (scaleLayerFlux s f) =
      Block4_2.subgridBoundaryFluxValue S (scaleLayerFlux s f) :=
  Block4_2.subgrid_gauss_stokes_qfrac S (scaleLayerFlux s f)

/-- A pairing transport records the exact metric-weight transformation needed
to preserve orthogonality. The law is explicit; B4.1's unit-weight theorem is
not silently promoted to arbitrary rescaled metrics. -/
structure HodgeMetricTransport (α : Type) where
  transform : α → α
  beforePairing : α → α → Int
  afterPairing : α → α → Int
  weightsMatched : ∀ u v,
    afterPairing (transform u) (transform v) = beforePairing u v

def PairingOrthogonal {α : Type} (pairing : α → α → Int) (u v : α) : Prop :=
  pairing u v = 0

theorem hodge_orthogonality_under_matched_metric {α : Type}
    (T : HodgeMetricTransport α) (u v : α)
    (h : PairingOrthogonal T.beforePairing u v) :
    PairingOrthogonal T.afterPairing (T.transform u) (T.transform v) := by
  unfold PairingOrthogonal at *
  rw [T.weightsMatched]
  exact h

/-- A B4.2 subgrid together with an explicit split of its boundary into an
outer boundary and one interface/seam contribution. -/
structure SubgridCluster (m n p : Nat) where
  region : Block4_2.Subgrid m n p
  outerBoundary : Block4_2.LayerFlux3 m n p → Int
  seamFlux : Block4_2.LayerFlux3 m n p → Int
  boundarySplit : ∀ f : Block4_2.LayerFlux3 m n p,
    Block4_2.subgridBoundaryFluxNumerator region f = outerBoundary f + seamFlux f

def unionSubgrid {m n p : Nat} (A B : Block4_2.Subgrid m n p) :
    Block4_2.Subgrid m n p :=
  ⟨fun cell => A.cells cell || B.cells cell⟩

/-- Additivity of the selected-cell sum for disjoint clusters. -/
def DisjointSubgrids {m n p : Nat} (A B : Block4_2.Subgrid m n p) : Prop :=
  ∀ cell, A.cells cell = true → B.cells cell = false

private theorem selectedInt_union_eq_add (a b : Bool)
    (h : a = true → b = false) :
    Block4_2.selectedInt (a || b) =
      Block4_2.selectedInt a + Block4_2.selectedInt b := by
  cases a <;> cases b <;> simp_all [Block4_2.selectedInt]

private theorem sumFinInt_congr_local {N : Nat} {f g : Fin N → Int}
    (h : ∀ i, f i = g i) : sumFinInt N f = sumFinInt N g := by
  induction N with
  | zero => rfl
  | succ N ih =>
      simp [sumFinInt, ih, h]

private theorem sumCubeCellsInt_add {m n p : Nat}
    (g h : Block4_2.CubeCell3 m n p → Int) :
    Block4_2.sumCubeCellsInt (fun c => g c + h c) =
      Block4_2.sumCubeCellsInt g + Block4_2.sumCubeCellsInt h := by
  unfold Block4_2.sumCubeCellsInt
  have hsum (k : Fin p) :
      sumFinInt n (fun j => sumFinInt m (fun i => g (i,j,k) + h (i,j,k))) =
        sumFinInt n (fun j => sumFinInt m (fun i => g (i,j,k))) +
        sumFinInt n (fun j => sumFinInt m (fun i => h (i,j,k))) := by
    rw [← sumFinInt_add]
    apply sumFinInt_congr_local
    intro j
    exact sumFinInt_add _ _ _
  calc
    sumFinInt p (fun k => sumFinInt n (fun j => sumFinInt m
        (fun i => g (i,j,k) + h (i,j,k)))) =
      sumFinInt p (fun k =>
        sumFinInt n (fun j => sumFinInt m (fun i => g (i,j,k))) +
        sumFinInt n (fun j => sumFinInt m (fun i => h (i,j,k)))) :=
      sumFinInt_congr_local hsum
    _ = _ := sumFinInt_add _ _ _

theorem subgridOutflow_union_add {m n p : Nat}
    (A B : Block4_2.Subgrid m n p) (f : Block4_2.LayerFlux3 m n p)
    (hdisj : DisjointSubgrids A B) :
    Block4_2.subgridOutflowNumerator (unionSubgrid A B) f =
      Block4_2.subgridOutflowNumerator A f +
        Block4_2.subgridOutflowNumerator B f := by
  unfold Block4_2.subgridOutflowNumerator unionSubgrid
  calc
    Block4_2.sumCubeCellsInt (fun c =>
        Block4_2.selectedInt (A.cells c || B.cells c) *
          Block4_2.cellBoundaryOutflowNumerator f c) =
      Block4_2.sumCubeCellsInt (fun c =>
        (Block4_2.selectedInt (A.cells c) * Block4_2.cellBoundaryOutflowNumerator f c) +
        (Block4_2.selectedInt (B.cells c) * Block4_2.cellBoundaryOutflowNumerator f c)) := by
          apply congrArg Block4_2.sumCubeCellsInt
          funext c
          rw [selectedInt_union_eq_add (A.cells c) (B.cells c) (fun ha => hdisj c ha)]
          exact Int.add_mul _ _ _
    _ = _ := sumCubeCellsInt_add _ _

/-- Two disjoint subgrid clusters glue along a matched, oppositely oriented
interface. The explicit `outer + seam` laws state exactly what each interface
adapter must discharge; the theorem then cancels the seam and proves the union
Gauss/Stokes balance. -/
theorem subgrid_cluster_gluing {m n p : Nat}
    (A B : SubgridCluster m n p) (f : Block4_2.LayerFlux3 m n p)
    (hdisj : DisjointSubgrids A.region B.region)
    (hseam : A.seamFlux f + B.seamFlux f = 0) :
    Block4_2.subgridBoundaryFluxNumerator (unionSubgrid A.region B.region) f =
      A.outerBoundary f + B.outerBoundary f := by
  calc
    Block4_2.subgridBoundaryFluxNumerator (unionSubgrid A.region B.region) f =
        Block4_2.subgridOutflowNumerator (unionSubgrid A.region B.region) f :=
      (Block4_2.subgrid_gauss_stokes _ _).symm
    _ = Block4_2.subgridOutflowNumerator A.region f +
        Block4_2.subgridOutflowNumerator B.region f :=
      subgridOutflow_union_add A.region B.region f hdisj
    _ = Block4_2.subgridBoundaryFluxNumerator A.region f +
        Block4_2.subgridBoundaryFluxNumerator B.region f := by
      rw [Block4_2.subgrid_gauss_stokes, Block4_2.subgrid_gauss_stokes]
    _ = A.outerBoundary f + B.outerBoundary f := by
      rw [A.boundarySplit f, B.boundarySplit f]
      omega

theorem subgrid_cluster_gluing_qfrac {m n p : Nat}
    (A B : SubgridCluster m n p) (f : Block4_2.LayerFlux3 m n p)
    (hdisj : DisjointSubgrids A.region B.region)
    (hseam : A.seamFlux f + B.seamFlux f = 0) :
    Block4_2.subgridBoundaryFluxValue (unionSubgrid A.region B.region) f =
      ⟨A.outerBoundary f + B.outerBoundary f, f.denominator⟩ := by
  unfold Block4_2.subgridBoundaryFluxValue
  rw [subgrid_cluster_gluing A B f hdisj hseam]

end Block4_5
