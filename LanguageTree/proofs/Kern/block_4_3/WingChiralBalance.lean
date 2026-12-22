import block_2_2.PlaquetteInterface
import block_3_1.StateModes
import block_4_0.CartierFoataHeap
import block_4_1.DiscreteVectorCalculus

namespace Block4_3

open GeometryGrammarV01

/-- The segment carrier is the verified twelve-generator carrier from B4.0. -/
abbrev Segment12 := Block4_0.Generator

/-- The variable center and both center-relative wing values use one positive denominator. -/
structure WingFrameQ where
  denominator : PositiveDenominator
  centerNumerator : Int
  leftNumerator : Int
  rightNumerator : Int
  deriving DecidableEq, Repr

def centerValue (w : WingFrameQ) : QFrac :=
  ⟨w.centerNumerator, w.denominator⟩

def leftWingValue (w : WingFrameQ) : QFrac :=
  ⟨w.leftNumerator, w.denominator⟩

def rightWingValue (w : WingFrameQ) : QFrac :=
  ⟨w.rightNumerator, w.denominator⟩

def leftWingPosition (w : WingFrameQ) : QFrac :=
  ⟨w.centerNumerator + w.leftNumerator, w.denominator⟩

def rightWingPosition (w : WingFrameQ) : QFrac :=
  ⟨w.centerNumerator + w.rightNumerator, w.denominator⟩

/-- Symmetric wing coordinate `X₊ = (X_L + X_R) / 2`, kept as an exact pair. -/
def wingPlus (w : WingFrameQ) : QFrac :=
  ⟨w.leftNumerator + w.rightNumerator,
    ⟨2 * w.denominator.val, Nat.mul_pos (by decide) w.denominator.property⟩⟩

/-- Antisymmetric wing coordinate `X₋ = (X_L - X_R) / 2`, kept as an exact pair. -/
def wingMinus (w : WingFrameQ) : QFrac :=
  ⟨w.leftNumerator - w.rightNumerator,
    ⟨2 * w.denominator.val, Nat.mul_pos (by decide) w.denominator.property⟩⟩

def wingSwap (w : WingFrameQ) : WingFrameQ :=
  { w with leftNumerator := w.rightNumerator, rightNumerator := w.leftNumerator }

def qfracNegB43 (x : QFrac) : QFrac := ⟨-x.numerator, x.denominator⟩

def qfracSameValueB43 (a b : QFrac) : Prop :=
  a.numerator * Int.ofNat b.denominator.val =
    b.numerator * Int.ofNat a.denominator.val

private theorem int_mul_twice_natDenom (x : Int) (d : PositiveDenominator) :
    x * Int.ofNat (2 * d.val) =
      x * Int.ofNat d.val + x * Int.ofNat d.val := by
  calc
    x * Int.ofNat (2 * d.val) = x * (2 * Int.ofNat d.val) := by
      congr 1
    _ = (x * 2) * Int.ofNat d.val := by rw [← Int.mul_assoc]
    _ = (x + x) * Int.ofNat d.val := by congr 1 <;> omega
    _ = x * Int.ofNat d.val + x * Int.ofNat d.val := Int.add_mul x x _

/-- The sum and difference recover the left coordinate exactly as a rational value. -/
theorem wing_recover_left (w : WingFrameQ) :
    qfracSameValueB43
      ⟨(wingPlus w).numerator + (wingMinus w).numerator,
        (wingPlus w).denominator⟩
      (leftWingValue w) := by
  unfold qfracSameValueB43
  simp only [wingPlus, wingMinus, leftWingValue]
  rw [int_mul_twice_natDenom]
  simp [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add,
    Int.add_assoc, Int.add_left_comm, Int.add_comm]
  simpa [Int.neg_mul] using (Int.add_assoc
      (w.leftNumerator * Int.ofNat w.denominator.val)
      (w.rightNumerator * Int.ofNat w.denominator.val)
      (-(w.rightNumerator * Int.ofNat w.denominator.val))).symm.trans
    (Int.add_neg_cancel_right _ _)

/-- The sum and difference recover the right coordinate exactly as a rational value. -/
theorem wingPlus_swap (w : WingFrameQ) : wingPlus (wingSwap w) = wingPlus w := by
  cases w
  simp [wingPlus, wingSwap, Int.add_comm]

theorem wingMinus_swap (w : WingFrameQ) :
    wingMinus (wingSwap w) = qfracNegB43 (wingMinus w) := by
  cases w
  simp [wingMinus, wingSwap, qfracNegB43, Int.neg_sub]

theorem centerValue_swap (w : WingFrameQ) :
    centerValue (wingSwap w) = centerValue w := by
  rfl

theorem wing_recover_right (w : WingFrameQ) :
    qfracSameValueB43
      ⟨(wingPlus w).numerator - (wingMinus w).numerator,
        (wingPlus w).denominator⟩
      (rightWingValue w) := by
  have h := wing_recover_left (wingSwap w)
  rw [wingPlus_swap, wingMinus_swap] at h
  simpa [qfracSameValueB43, leftWingValue, rightWingValue, wingSwap,
    Int.sub_eq_add_neg] using h

/-- Additive order in `Z₁₂`: the least positive `d` for which `d·k = 0`. -/
def additiveOrder12 (k : Segment12) : Nat :=
  12 / Nat.gcd k.val 12

inductive OrderSector12 where
  | order1 | order2 | order3 | order4 | order6 | order12
  deriving DecidableEq, Repr

def sectorOrder12 : OrderSector12 → Nat
  | .order1 => 1
  | .order2 => 2
  | .order3 => 3
  | .order4 => 4
  | .order6 => 6
  | .order12 => 12

def inOrderSector12 (sector : OrderSector12) (k : Segment12) : Prop :=
  additiveOrder12 k = sectorOrder12 sector

theorem additiveOrder12_classification (k : Segment12) :
    additiveOrder12 k = 1 ∨ additiveOrder12 k = 2 ∨
    additiveOrder12 k = 3 ∨ additiveOrder12 k = 4 ∨
    additiveOrder12 k = 6 ∨ additiveOrder12 k = 12 := by
  have h : ∀ k : Segment12,
      additiveOrder12 k = 1 ∨ additiveOrder12 k = 2 ∨
      additiveOrder12 k = 3 ∨ additiveOrder12 k = 4 ∨
      additiveOrder12 k = 6 ∨ additiveOrder12 k = 12 := by decide
  exact h k

private theorem additiveOrder12_bounded_minimum :
    ∀ k : Segment12,
      (additiveOrder12 k * k.val) % 12 = 0 ∧
      ∀ d : Fin 13, 0 < d.val → (d.val * k.val) % 12 = 0 →
        additiveOrder12 k ≤ d.val := by
  decide

theorem additiveOrder12_is_least_positive_period (k : Segment12) :
    (additiveOrder12 k * k.val) % 12 = 0 ∧
      ∀ d : Nat, 0 < d → (d * k.val) % 12 = 0 → additiveOrder12 k ≤ d := by
  obtain ⟨hperiod, hminimum⟩ := additiveOrder12_bounded_minimum k
  refine ⟨hperiod, ?_⟩
  intro d hd hzero
  by_cases hle : d ≤ 12
  · have hmin := hminimum ⟨d, by omega⟩ (by exact hd) (by exact hzero)
    exact hmin
  · have hbound : additiveOrder12 k ≤ 12 := by
      rcases additiveOrder12_classification k with h | h | h | h | h | h <;>
        simp [h] <;> omega
    omega

theorem orderSector12_complete (k : Segment12) :
    ∃ sector : OrderSector12, inOrderSector12 sector k := by
  rcases additiveOrder12_classification k with h | h | h | h | h | h
  · exact ⟨.order1, h⟩
  · exact ⟨.order2, h⟩
  · exact ⟨.order3, h⟩
  · exact ⟨.order4, h⟩
  · exact ⟨.order6, h⟩
  · exact ⟨.order12, h⟩

theorem sectorOrder12_injective (s t : OrderSector12)
    (h : sectorOrder12 s = sectorOrder12 t) : s = t := by
  cases s <;> cases t <;> simp [sectorOrder12] at h ⊢

theorem orderSector12_disjoint (s t : OrderSector12) (hst : s ≠ t) :
    ∀ k : Segment12, ¬ (inOrderSector12 s k ∧ inOrderSector12 t k) := by
  intro k hk
  apply hst
  apply sectorOrder12_injective s t
  exact hk.1.symm.trans hk.2

def isUnitResidue12 (k : Segment12) : Prop := Nat.gcd k.val 12 = 1

def order12Sector (k : Segment12) : Prop := inOrderSector12 .order12 k

def unitResidues12 (k : Segment12) : Prop :=
  k.val = 1 ∨ k.val = 5 ∨ k.val = 7 ∨ k.val = 11

theorem order12_iff_unitResidue12 (k : Segment12) :
    inOrderSector12 .order12 k ↔ isUnitResidue12 k := by
  have h : ∀ k : Segment12,
      (additiveOrder12 k = 12 ↔ Nat.gcd k.val 12 = 1) := by decide
  simpa [inOrderSector12, sectorOrder12, isUnitResidue12] using h k

/-- The order-12 sector is exactly the units `{1,5,7,11}` of `Z₁₂`. -/
theorem order12Sector_iff_unitResidues12 (k : Segment12) :
    order12Sector k ↔ unitResidues12 k := by
  have h : ∀ k : Segment12,
      (additiveOrder12 k = 12 ↔
        (k.val = 1 ∨ k.val = 5 ∨ k.val = 7 ∨ k.val = 11)) := by decide
  simpa [order12Sector, inOrderSector12, sectorOrder12, unitResidues12] using h k

theorem unitResidues12_iff_coprime (k : Segment12) :
    unitResidues12 k ↔ isUnitResidue12 k := by
  have h : ∀ k : Segment12,
      ((k.val = 1 ∨ k.val = 5 ∨ k.val = 7 ∨ k.val = 11) ↔
        Nat.gcd k.val 12 = 1) := by decide
  simpa [unitResidues12, isUnitResidue12] using h k

/-- Finite planar carriers are the oriented Block-2 square-grid carriers. -/
abbrev PlanarVertex (m n : Nat) := Block2_2.GridVertex m n
abbrev PlanarEdge (m n : Nat) := Block2_2.GridEdge m n
abbrev PlanarFace (m n : Nat) := Block2_2.Plaquette m n
abbrev PlanarEdgeChain (m n : Nat) := Block2_2.EdgeChain m n

def planarOrientationSign (positive : Bool) : Int := if positive then 1 else -1

inductive SquareBoundarySide where
  | bottom | right | top | left
  deriving DecidableEq, Repr

/-- Positive square orientation: bottom/right are positive, top/left negative. -/
def inducedBoundarySign : SquareBoundarySide → Int
  | .bottom => 1
  | .right => 1
  | .top => -1
  | .left => -1

/-- A chain coefficient with an explicit choice of edge orientation. -/
def planarEdgeContribution {m n : Nat} (chain : PlanarEdgeChain m n)
    (edge : PlanarEdge m n) (positive : Bool) : Int :=
  planarOrientationSign positive * chain edge

theorem planarOrientationSign_reverse (positive : Bool) :
    planarOrientationSign (!positive) = -planarOrientationSign positive := by
  cases positive <;> rfl

theorem planarEdgeContribution_reverse {m n : Nat}
    (chain : PlanarEdgeChain m n) (edge : PlanarEdge m n) (positive : Bool) :
    planarEdgeContribution chain edge (!positive) =
      -planarEdgeContribution chain edge positive := by
  cases positive <;> simp [planarEdgeContribution, planarOrientationSign] <;> omega

theorem inducedBoundarySign_values (side : SquareBoundarySide) :
    inducedBoundarySign side =
      (match side with | .bottom => 1 | .right => 1 | .top => -1 | .left => -1) := by
  cases side <;> rfl

/-- The explicit oriented plaquette boundary is inherited from Block 2.2. -/
def planarPlaquetteBoundary {m n : Nat} (faces : Block2_2.FaceChain m n) :
    PlanarEdgeChain m n := Block2_2.boundary2 faces

/-- Finite sum over the canonical two-coordinate plaquette carrier. -/
def sumPlanarFaceInt {m n : Nat} (f : PlanarFace m n → Int) : Int :=
  sumFinInt m (fun i => sumFinInt n (fun j => f (i, j)))

/-- A singleton-supported planar face sum reduces to its selected coefficient. -/
theorem sumPlanarFaceInt_singleton {m n : Nat}
    (face : PlanarFace m n) (f : PlanarFace m n → Int) :
    sumPlanarFaceInt (fun p => if p = face then f p else 0) = f face := by
  rcases face with ⟨a, b⟩
  unfold sumPlanarFaceInt
  have hinner : ∀ i : Fin m,
      sumFinInt n (fun j => if (i, j) = (a, b) then f (i, j) else 0) =
        if i = a then f (a, b) else 0 := by
    intro i
    by_cases hi : i = a
    · subst i
      simp only [Prod.mk.injEq, and_self, true_and]
      change sumFinInt n (fun j => if j = b then f (a, j) else 0) = f (a, b)
      exact sumFinInt_singleton n b (fun j => f (a, j))
    · have hneq : ∀ j : Fin n, (i, j) ≠ (a, b) := by
        intro j hj
        exact hi (congrArg Prod.fst hj)
      simp [hneq, hi, sumFinInt_zero]
  rw [show (fun i => sumFinInt n (fun j =>
      if (i, j) = (a, b) then f (i, j) else 0)) =
      (fun i => if i = a then f (a, b) else 0) from funext hinner]
  simpa using sumFinInt_singleton m a (fun _ => f (a, b))

/-- Negation is preserved by the nested finite planar-face sum. -/
theorem sumPlanarFaceInt_neg {m n : Nat} (f : PlanarFace m n → Int) :
    sumPlanarFaceInt (fun p => -f p) = -sumPlanarFaceInt f := by
  simp [sumPlanarFaceInt, sumFinInt_neg]

/-- Subtraction is preserved by the nested finite planar-face sum. -/
theorem sumPlanarFaceInt_sub {m n : Nat}
    (f g : PlanarFace m n → Int) :
    sumPlanarFaceInt (fun p => f p - g p) = sumPlanarFaceInt f - sumPlanarFaceInt g := by
  simp [sumPlanarFaceInt, sumFinInt_sub]

/-- The finite sum of the zero face chain is zero. -/
theorem sumPlanarFaceInt_zero {m n : Nat} :
    sumPlanarFaceInt (fun _ : PlanarFace m n => 0) = 0 := by
  simp [sumPlanarFaceInt, sumFinInt_zero]

/-- Summing a face coefficient against one unit plaquette boundary picks the
corresponding face coefficient. -/
theorem sumPlanarFaceInt_weighted_singleton {m n : Nat}
    (face : PlanarFace m n) (faces : Block2_2.FaceChain m n) :
    sumPlanarFaceInt (fun p => faces p * (if p = face then 1 else 0)) =
      faces face := by
  have hfun : (fun p : PlanarFace m n =>
      faces p * (if p = face then 1 else 0)) =
      (fun p => if p = face then faces p else 0) := by
    funext p
    by_cases hp : p = face <;> simp [hp]
  rw [hfun]
  exact sumPlanarFaceInt_singleton face faces

/-- The boundary of one unit plaquette, as a finite edge chain. -/
def unitPlaquetteBoundary {m n : Nat} (face : PlanarFace m n) :
    PlanarEdgeChain m n :=
  Block2_2.boundary2 (fun p => if p = face then 1 else 0)

/-- Sum of the oriented boundaries of all plaquettes, weighted by their face
chain coefficients. -/
def planarFaceBoundarySum {m n : Nat} (faces : Block2_2.FaceChain m n) :
    PlanarEdgeChain m n := fun e =>
  sumPlanarFaceInt (fun face => faces face * unitPlaquetteBoundary face e)

/-- The finite weighted sum of elementary plaquette boundaries agrees exactly
with the induced Block-2.2 boundary operator. -/
theorem planarFaceBoundarySum_eq_boundary2 {m n : Nat}
    (faces : Block2_2.FaceChain m n) :
    planarFaceBoundarySum faces = Block2_2.boundary2 faces := by
  funext e
  cases e with
  | inl h =>
    by_cases habove : h.2.val < n <;> by_cases hbelow : 0 < h.2.val <;>
      simp [planarFaceBoundarySum, unitPlaquetteBoundary,
        sumPlanarFaceInt_weighted_singleton, sumPlanarFaceInt_neg,
        sumPlanarFaceInt_sub,
        Block2_2.boundary2,
        habove, hbelow, sumPlanarFaceInt_zero, Int.mul_neg, Int.mul_sub, eq_comm]
  | inr v =>
    by_cases hleft : 0 < v.1.val <;> by_cases hright : v.1.val < m <;>
      simp [planarFaceBoundarySum, unitPlaquetteBoundary,
        sumPlanarFaceInt_weighted_singleton, sumPlanarFaceInt_neg,
        sumPlanarFaceInt_sub,
        Block2_2.boundary2,
        hleft, hright, sumPlanarFaceInt_zero, Int.mul_neg, Int.mul_sub, eq_comm]

/-- The finite signed enclosure chain is the induced oriented boundary of the
selected plaquette 2-chain.  Its coefficients use bottom/right positive and
top/left negative, as fixed above. -/
def planarEnclosureBoundary {m n : Nat} (faces : Block2_2.FaceChain m n) :
    PlanarEdgeChain m n := planarPlaquetteBoundary faces

/-- The induced boundary is exactly the finite enclosure chain. -/
theorem planarEnclosure_is_induced_boundary {m n : Nat}
    (faces : Block2_2.FaceChain m n) :
    planarEnclosureBoundary faces = Block2_2.boundary2 faces := rfl

/-- The oriented enclosure has no vertex boundary: this is the finite planar
Stokes identity `∂₁ ∘ ∂₂ = 0` on the selected plaquette chain. -/
theorem planarEnclosure_boundary_zero {m n : Nat}
    (faces : Block2_2.FaceChain m n) (v : PlanarVertex m n) :
    Block2_2.boundary1 (planarEnclosureBoundary faces) v = 0 := by
  exact Block2_2.boundarySquaredZero m n faces v

/-- The coefficient of an oriented horizontal edge is the value on the face
above minus the value on the face below; absent exterior faces contribute 0. -/
theorem planarHorizontalBoundaryCoefficient {m n : Nat}
    (faces : Block2_2.FaceChain m n) (e : Block2_2.HorizontalEdge m n) :
    planarEnclosureBoundary faces (Sum.inl e) =
      (if h : e.2.val < n then faces (e.1, ⟨e.2.val, h⟩) else 0) -
      (if h : 0 < e.2.val then
        faces (e.1, ⟨e.2.val - 1, by have := e.2.isLt; omega⟩) else 0) := by
  rfl

/-- The coefficient of an oriented vertical edge is the value on the face to
the left minus the value on the face to the right; absent exterior faces
contribute 0. -/
theorem planarVerticalBoundaryCoefficient {m n : Nat}
    (faces : Block2_2.FaceChain m n) (e : Block2_2.VerticalEdge m n) :
    planarEnclosureBoundary faces (Sum.inr e) =
      (if h : 0 < e.1.val then
        faces (⟨e.1.val - 1, by have := e.1.isLt; omega⟩, e.2) else 0) -
      (if h : e.1.val < m then faces (⟨e.1.val, h⟩, e.2) else 0) := by
  rfl

/-- Adjacent plaquettes with equal coefficients cancel on their shared
horizontal edge. -/
theorem planarHorizontalInterior_cancels {m n : Nat}
    (faces : Block2_2.FaceChain m n) (e : Block2_2.HorizontalEdge m n)
    (hbelow : 0 < e.2.val) (habove : e.2.val < n)
    (heq : faces (e.1, ⟨e.2.val, habove⟩) =
      faces (e.1, ⟨e.2.val - 1, by have := e.2.isLt; omega⟩)) :
    planarEnclosureBoundary faces (Sum.inl e) = 0 := by
  simp [planarEnclosureBoundary, planarPlaquetteBoundary,
    Block2_2.boundary2, habove, hbelow]
  omega

/-- Adjacent plaquettes with equal coefficients cancel on their shared
vertical edge. -/
theorem planarVerticalInterior_cancels {m n : Nat}
    (faces : Block2_2.FaceChain m n) (e : Block2_2.VerticalEdge m n)
    (hleft : 0 < e.1.val) (hright : e.1.val < m)
    (heq : faces (⟨e.1.val - 1, by have := e.1.isLt; omega⟩, e.2) =
      faces (⟨e.1.val, hright⟩, e.2)) :
    planarEnclosureBoundary faces (Sum.inr e) = 0 := by
  simp [planarEnclosureBoundary, planarPlaquetteBoundary,
    Block2_2.boundary2, hleft, hright]
  omega

/-- A finite edge-chain circulation against the induced enclosure boundary. -/
def planarCirculation {m n : Nat} (chain : PlanarEdgeChain m n)
    (faces : Block2_2.FaceChain m n) : Int :=
  sumFinInt (n + 1) (fun j => sumFinInt m (fun i =>
      chain (Sum.inl (i, j)) * planarEnclosureBoundary faces (Sum.inl (i, j)))) +
    sumFinInt n (fun j => sumFinInt (m + 1) (fun i =>
      chain (Sum.inr (i, j)) * planarEnclosureBoundary faces (Sum.inr (i, j))))

/-- Pair the edge chain with the explicit finite sum of unit plaquette
boundaries, before identifying it with the induced `boundary2`. -/
def planarCirculationOfFaceBoundarySum {m n : Nat}
    (chain : PlanarEdgeChain m n) (faces : Block2_2.FaceChain m n) : Int :=
  sumFinInt (n + 1) (fun j => sumFinInt m (fun i =>
      chain (Sum.inl (i, j)) * planarFaceBoundarySum faces (Sum.inl (i, j)))) +
    sumFinInt n (fun j => sumFinInt (m + 1) (fun i =>
      chain (Sum.inr (i, j)) * planarFaceBoundarySum faces (Sum.inr (i, j))))

/-- The finite sum of elementary plaquette circulations equals the global
induced-boundary circulation, with no exterior contribution convention. -/
theorem planarCirculation_eq_faceBoundarySum {m n : Nat}
    (chain : PlanarEdgeChain m n) (faces : Block2_2.FaceChain m n) :
    planarCirculationOfFaceBoundarySum chain faces = planarCirculation chain faces := by
  simp [planarCirculationOfFaceBoundarySum, planarCirculation,
    planarFaceBoundarySum_eq_boundary2, planarEnclosureBoundary,
    planarPlaquetteBoundary]

/-- The chirally weighted enclosure numerator; denominator data remains in
`WingFrameQ`, and this is an exact integer numerator observable. -/
def chiralPlanarCirculation {m n : Nat} (w : WingFrameQ)
    (chain : PlanarEdgeChain m n) (faces : Block2_2.FaceChain m n) : Int :=
  (wingMinus w).numerator * planarCirculation chain faces

/-- The symmetric wing numerator is unchanged by exchanging wings. -/
theorem wingPlusNumerator_swap (w : WingFrameQ) :
    (wingPlus (wingSwap w)).numerator = (wingPlus w).numerator := by
  exact congrArg QFrac.numerator (wingPlus_swap w)

/-- The chiral planar observable reverses sign under exchange of the wings. -/
theorem chiralPlanarCirculation_wingSwap {m n : Nat} (w : WingFrameQ)
    (chain : PlanarEdgeChain m n) (faces : Block2_2.FaceChain m n) :
    chiralPlanarCirculation (wingSwap w) chain faces =
      -chiralPlanarCirculation w chain faces := by
  simp [chiralPlanarCirculation, wingMinus_swap, qfracNegB43, Int.neg_mul]

/-- Reversing every edge coefficient reverses the signed enclosure circulation. -/
theorem planarCirculation_reverse {m n : Nat} (chain : PlanarEdgeChain m n)
    (faces : Block2_2.FaceChain m n) :
    planarCirculation (fun e => -chain e) faces =
      -planarCirculation chain faces := by
  simp [planarCirculation, Int.neg_mul, sumFinInt_neg, Int.neg_add]

/-- Reversing orientation and exchanging wings together preserves the chiral
planar numerator. -/
theorem chiralPlanarCirculation_doubleReverse {m n : Nat} (w : WingFrameQ)
    (chain : PlanarEdgeChain m n) (faces : Block2_2.FaceChain m n) :
    chiralPlanarCirculation (wingSwap w) (fun e => -chain e) faces =
      chiralPlanarCirculation w chain faces := by
  unfold chiralPlanarCirculation
  rw [wingMinus_swap, planarCirculation_reverse]
  simp [qfracNegB43, Int.neg_mul, Int.mul_neg]

/-- Restrict the chirally weighted circulation to one arithmetic `Z12`
order sector. The sector predicate is independent of wing orientation. -/
def sectorChiralCirculation {m n : Nat} (sector : OrderSector12)
    (k : Segment12) (w : WingFrameQ) (chain : PlanarEdgeChain m n)
    (faces : Block2_2.FaceChain m n) : Int :=
  if decide (additiveOrder12 k = sectorOrder12 sector) then
    chiralPlanarCirculation w chain faces else 0

/-- In every fixed order sector the chiral observable is odd under wing swap. -/
theorem sectorChiralCirculation_wingSwap {m n : Nat}
    (sector : OrderSector12) (k : Segment12) (w : WingFrameQ)
    (chain : PlanarEdgeChain m n) (faces : Block2_2.FaceChain m n) :
    sectorChiralCirculation sector k (wingSwap w) chain faces =
      -sectorChiralCirculation sector k w chain faces := by
  by_cases h : additiveOrder12 k = sectorOrder12 sector <;>
    simp [sectorChiralCirculation, h, chiralPlanarCirculation_wingSwap]

/-- For each residue there is exactly one active sector, and the sector-gated
chirality therefore recovers the ungated observable in that sector. -/
theorem sectorChiralCirculation_complete {m n : Nat} (k : Segment12)
    (w : WingFrameQ) (chain : PlanarEdgeChain m n)
    (faces : Block2_2.FaceChain m n) :
    ∃ sector : OrderSector12,
      sectorChiralCirculation sector k w chain faces =
        chiralPlanarCirculation w chain faces := by
  obtain ⟨sector, hsector⟩ := orderSector12_complete k
  change additiveOrder12 k = sectorOrder12 sector at hsector
  exact ⟨sector, by
    simp [sectorChiralCirculation, hsector]
  ⟩

end Block4_3
