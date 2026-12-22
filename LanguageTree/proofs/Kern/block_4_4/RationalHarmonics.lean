import block_3_1.StateModes
import block_3_6.FiberForms
import block_4_3.WingChiralBalance

namespace Block4_4

open GeometryGrammarV01

/-- The six B3.1 rational projector labels, read as their target periods. -/
def modePeriod : Block3_1.ModeBlock → Nat
  | .constant => 1
  | .order2 => 2
  | .order3 => 3
  | .order4 => 4
  | .order6 => 6
  | .order12 => 12

/-- All B3.1 target periods are among the six B4.4 rational labels. -/
theorem modePeriod_target (mode : Block3_1.ModeBlock) :
    modePeriod mode = 1 ∨ modePeriod mode = 2 ∨ modePeriod mode = 3 ∨
    modePeriod mode = 4 ∨ modePeriod mode = 6 ∨ modePeriod mode = 12 := by
  cases mode <;> simp [modePeriod]

/-- The B4.3 segment, B3.6 site-major 24D fiber, and B4.3 wing frame form
the combined point carrier. The wing coordinates retain their shared positive
denominator through `WingFrameQ`. -/
structure HarmonicProductIndex where
  segment : Block4_3.Segment12
  fiber : Block3_6.Fiber24
  wings : Block4_3.WingFrameQ

/-- Exact integer 12-cycle states carried over the combined product index. -/
abbrev HarmonicProductState :=
  Block3_1.ProductCycleState HarmonicProductIndex

/-- The B3.1 scaled integer numerator projector lifted to the combined
segment–fiber–wing product index. -/
def scaledProductModeProjector (mode : Block3_1.ModeBlock)
    (x : HarmonicProductState) : HarmonicProductState :=
  Block3_1.scaledProductModeProjector mode x

/-- The six rational projector numerators reconstruct twelve times every
cycle state, pointwise over the combined product carrier. -/
theorem scaledProductMode_reconstruction (x : HarmonicProductState) :
    (fun p => Block3_1.scaledModeSum (x p)) =
      (fun p i => (12 : Int) * x p i) := by
  exact Block3_1.scaledProductMode_reconstruction x

/-- Each lifted projector has the exact B3.1 scaled idempotence law. -/
theorem scaledProductMode_idempotent (mode : Block3_1.ModeBlock)
    (x : HarmonicProductState) :
    scaledProductModeProjector mode (scaledProductModeProjector mode x) =
      (fun p i => (12 : Int) * scaledProductModeProjector mode x p i) := by
  exact Block3_1.scaledProductMode_idempotent mode x

/-- Distinct lifted B3.1 projector numerators compose to zero. -/
theorem scaledProductMode_orthogonal {k l : Block3_1.ModeBlock}
    (hne : k ≠ l) (x : HarmonicProductState) :
    scaledProductModeProjector k (scaledProductModeProjector l x) =
      (fun _ _ => 0) := by
  funext p
  exact Block3_1.scaledMode_orthogonal hne (x p)

/-- Every residue's additive order is represented by exactly one of the six
B3.1 target labels. -/
theorem segmentOrder_has_modeLabel (k : Block4_3.Segment12) :
    ∃ mode : Block3_1.ModeBlock,
      Block4_3.additiveOrder12 k = modePeriod mode := by
  rcases Block4_3.additiveOrder12_classification k with h | h | h | h | h | h
  · exact ⟨.constant, h⟩
  · exact ⟨.order2, h⟩
  · exact ⟨.order3, h⟩
  · exact ⟨.order4, h⟩
  · exact ⟨.order6, h⟩
  · exact ⟨.order12, h⟩

/-- The B3.6 fiber decomposition is preserved at every point of the combined
product carrier. -/
theorem fiberProjector_reconstruction (p : HarmonicProductIndex) :
    (fun ia => Block3_6.P_ax p.fiber ia + Block3_6.P_res p.fiber ia) =
      p.fiber := by
  exact Block3_6.projector_reconstruction p.fiber

/-- The product-index fiber projection is a pointwise exact reconstruction. -/
theorem productFiberProjector_reconstruction :
    (fun (p : HarmonicProductIndex) ia =>
      Block3_6.P_ax p.fiber ia + Block3_6.P_res p.fiber ia) =
      (fun (p : HarmonicProductIndex) ia => p.fiber ia) := by
  funext p
  exact fiberProjector_reconstruction p

/-- The B3.6 axial/reserve metric orthogonality also holds at each combined
product point. -/
theorem fiberProjector_metric_orthogonal
    (x y : Block3_6.Fiber24) :
    Block3_6.fiberMetric (Block3_6.P_ax x) (Block3_6.P_res y) = 0 := by
  exact Block3_6.projector_metric_orthogonal x y

/-- Exact rational-valued product states retain the B3.1 common-denominator
projector API at every combined index. -/
abbrev HarmonicFractionProductState :=
  HarmonicProductIndex → Block3_1.FractionScaledModeState

/-- Lift the normalized B3.1 QFrac projector to the combined product index. -/
def fractionProductModeProjector (mode : Block3_1.ModeBlock)
    (x : HarmonicFractionProductState) : HarmonicFractionProductState :=
  fun p => Block3_1.modeProjector mode (x p)

/-- The lifted normalized projector keeps the exact B3.1 QFrac-value
idempotence law at every site and product index. -/
theorem fractionProductMode_idempotent_value
    (mode : Block3_1.ModeBlock) (x : HarmonicFractionProductState)
    (p : HarmonicProductIndex) (i : Fin 12) :
    Block3_1.sameModeCoefficientValue
      ((fractionProductModeProjector mode
        (fractionProductModeProjector mode x) p).at i)
      ((fractionProductModeProjector mode x p).at i) := by
  exact Block3_1.modeProjector_idempotent_value mode (x p) i

/-- One B4.4 group-generator step on a 12-cycle state. -/
def harmonicStep (x : Block2_1.CycleState) : Block2_1.CycleState :=
  Block2_1.cycleShift x

/-- Lift the C12 generator step pointwise over the combined product index. -/
def harmonicProductStep (x : HarmonicProductState) : HarmonicProductState :=
  fun p => harmonicStep (x p)

/-- Iterated group action, defined using the verified finite 12-cycle shifts. -/
def harmonicProductStepIter (n : Nat) (x : HarmonicProductState) :
    HarmonicProductState := fun p => Block2_1.cycleShiftIter n (x p)

/-- Twelve generator steps return every combined product state exactly. -/
theorem harmonicProductStep_period12 (x : HarmonicProductState) :
    harmonicProductStepIter 12 x = x := by
  funext p
  exact Block2_1.cycleShift_period_12 (x p)

/-- B3.1's six scaled projectors commute with the B4.4 one-step action. -/
theorem scaledProductMode_commutes_step (mode : Block3_1.ModeBlock)
    (x : HarmonicProductState) :
    scaledProductModeProjector mode (harmonicProductStep x) =
      harmonicProductStep (scaledProductModeProjector mode x) := by
  exact Block3_1.scaledProductMode_commutes_shift mode x

/-- They also preserve the B2.1 cycle Laplacian coordinatewise. -/
theorem scaledProductMode_commutes_laplacian (mode : Block3_1.ModeBlock)
    (x : HarmonicProductState) :
    (fun p => Block3_1.scaledModeProjector mode
      (Block2_1.cycleLaplacian (x p))) =
    (fun p => Block2_1.cycleLaplacian
      (Block3_1.scaledModeProjector mode (x p))) := by
  exact Block3_1.scaledProductMode_commutes_laplacian mode x

/-- The B3.6 `+3` fiber generator preserves the axial/reserve split. -/
def fiberGeneratorStep (x : Block3_6.Fiber24) : Block3_6.Fiber24 :=
  Block3_6.shiftPlus3 x

/-- The axial fiber projector commutes with the B3.6 `+3` step. -/
theorem fiberAxial_commutes_step (x : Block3_6.Fiber24) :
    Block3_6.P_ax (fiberGeneratorStep x) =
      fiberGeneratorStep (Block3_6.P_ax x) := by
  funext ia
  simp [fiberGeneratorStep, Block3_6.P_ax, Block3_6.shiftPlus3,
    Block3_6.axialFlag_shiftPlus3]

/-- The reserve fiber projector commutes with the B3.6 `+3` step. -/
theorem fiberReserve_commutes_step (x : Block3_6.Fiber24) :
    Block3_6.P_res (fiberGeneratorStep x) =
      fiberGeneratorStep (Block3_6.P_res x) := by
  funext ia
  simp [fiberGeneratorStep, Block3_6.P_res, Block3_6.shiftPlus3,
    Block3_6.axialFlag_shiftPlus3]

/-- A rational generator is its exact initial QFrac value and one-step map. -/
structure RationalGenerator where
  initial : QFrac
  step : QFrac → QFrac

/-- Exact rational unfolding generated by `initial` and `step`. -/
def rationalOrbit (g : RationalGenerator) : Nat → QFrac
  | 0 => g.initial
  | n + 1 => g.step (rationalOrbit g n)

/-- The rational unfolding obeys its declared one-step recurrence. -/
theorem rationalOrbit_succ (g : RationalGenerator) (n : Nat) :
    rationalOrbit g (n + 1) = g.step (rationalOrbit g n) := rfl

/-- The orbit step remains in the exact positive-denominator QFrac carrier. -/
theorem rationalOrbit_positive_denominator (g : RationalGenerator) (n : Nat) :
    0 < (rationalOrbit g n).denominator.val :=
  (rationalOrbit g n).denominator.property

/-- A period predicate for an exact sequence of rational values. -/
def HasRationalPeriod (f : Nat → QFrac) (p : Nat) : Prop :=
  0 < p ∧ ∀ n, f (n + p) = f n

/-- Elementary primality predicate on natural numbers, independent of Mathlib. -/
def IsPrimeB44 (p : Nat) : Prop :=
  1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Exact prime period: the period is prime and no smaller positive period
works. This definition makes no claim that any orbit has such a period. -/
def ExactPrimePeriod (f : Nat → QFrac) (p : Nat) : Prop :=
  IsPrimeB44 p ∧ HasRationalPeriod f p ∧
    ∀ q, 0 < q → q < p → ¬ HasRationalPeriod f q

/-- A prime orbit is resonant with a mode precisely when its prime period
divides that mode's target label. -/
def PrimeModeResonant (mode : Block3_1.ModeBlock)
    (f : Nat → QFrac) (p : Nat) : Prop :=
  ExactPrimePeriod f p ∧ p ∣ modePeriod mode

/-- The corresponding nonresonance predicate is the complementary divisibility
condition for an exact prime-period orbit. -/
def PrimeModeNonresonant (mode : Block3_1.ModeBlock)
    (f : Nat → QFrac) (p : Nat) : Prop :=
  ExactPrimePeriod f p ∧ ¬ p ∣ modePeriod mode

/-- Resonant and nonresonant prime-period classifications are disjoint. -/
theorem primeMode_resonance_disjoint (mode : Block3_1.ModeBlock)
    (f : Nat → QFrac) (p : Nat) :
    ¬ (PrimeModeResonant mode f p ∧ PrimeModeNonresonant mode f p) := by
  intro h
  exact h.2.2 h.1.2

/-- The resonance predicates partition any already established exact
prime-period orbit into the two declared cases. -/
theorem primeMode_resonance_partition (mode : Block3_1.ModeBlock)
    (f : Nat → QFrac) (p : Nat) (h : ExactPrimePeriod f p) :
    PrimeModeResonant mode f p ∨ PrimeModeNonresonant mode f p := by
  by_cases hp : p ∣ modePeriod mode
  · exact Or.inl ⟨h, hp⟩
  · exact Or.inr ⟨h, hp⟩

/-- Orbit of zero under repeated addition of a segment residue in Z12. -/
def segmentOrbit (k : Block4_3.Segment12) (n : Nat) : Block4_3.Segment12 :=
  ⟨(n * k.val) % 12, Nat.mod_lt _ (by decide)⟩

/-- The additive-order label is an actual period of the residue orbit. -/
theorem segmentOrbit_additiveOrder_period
    (k : Block4_3.Segment12) (n : Nat) :
    segmentOrbit k (n + Block4_3.additiveOrder12 k) = segmentOrbit k n := by
  apply Fin.ext
  change ((n + Block4_3.additiveOrder12 k) * k.val) % 12 =
    (n * k.val) % 12
  rw [Nat.add_mul, Nat.add_mod]
  obtain ⟨hperiod, _⟩ := Block4_3.additiveOrder12_is_least_positive_period k
  simp [hperiod]

/-- No smaller positive period returns this residue orbit to zero. -/
theorem segmentOrbit_additiveOrder_minimal
    (k : Block4_3.Segment12) (d : Nat) (hd : 0 < d)
    (hreturn : segmentOrbit k d = 0) :
    Block4_3.additiveOrder12 k ≤ d := by
  have hmod : (d * k.val) % 12 = 0 := by
    have := congrArg Fin.val hreturn
    exact this
  exact (Block4_3.additiveOrder12_is_least_positive_period k).2 d hd hmod

/-- The exact segment orbit period is one of the six rational mode labels. -/
theorem segmentOrbit_exact_period_has_modeLabel
    (k : Block4_3.Segment12) :
    ∃ mode : Block3_1.ModeBlock,
      (segmentOrbit k (modePeriod mode) = 0 ∧
        ∀ d, 0 < d → segmentOrbit k d = 0 → modePeriod mode ≤ d) := by
  obtain ⟨mode, hmode⟩ := segmentOrder_has_modeLabel k
  refine ⟨mode, ?_, ?_⟩
  · have hperiod := (Block4_3.additiveOrder12_is_least_positive_period k).1
    apply Fin.ext
    change (modePeriod mode * k.val) % 12 = 0
    rw [← hmode]
    exact hperiod
  · intro d hd hreturn
    exact hmode ▸ segmentOrbit_additiveOrder_minimal k d hd hreturn

/-- Iterate an arbitrary rational generator step exactly `n` times. -/
def rationalStepIter (R : QFrac → QFrac) : Nat → QFrac → QFrac
  | 0, x => x
  | n + 1, x => R (rationalStepIter R n x)

/-- The recurrence orbit at `n + m` is exactly `m` further applications of
the declared rational step to the value at `n`. -/
theorem rationalOrbit_add (g : RationalGenerator) (n m : Nat) :
    rationalOrbit g (n + m) =
      rationalStepIter g.step m (rationalOrbit g n) := by
  induction m with
  | zero => simp [rationalStepIter]
  | succ m ih =>
    rw [Nat.add_succ, rationalOrbit_succ, rationalStepIter, ih]

/-- A fixed point of the `p`-fold rational step induces a p-periodic orbit. -/
theorem rationalOrbit_hasPeriod_of_iterate_fixed
    (g : RationalGenerator) (p : Nat) (hp : 0 < p)
    (hfixed : rationalStepIter g.step p g.initial = g.initial) :
    HasRationalPeriod (rationalOrbit g) p := by
  refine ⟨hp, ?_⟩
  intro n
  induction n with
  | zero =>
      rw [rationalOrbit_add]
      simpa [rationalOrbit] using hfixed
  | succ n ih =>
      calc
        rationalOrbit g (n + 1 + p) = rationalOrbit g ((n + p) + 1) := by
          congr 1 <;> omega
        _ = g.step (rationalOrbit g (n + p)) := rfl
        _ = g.step (rationalOrbit g n) := congrArg g.step ih
        _ = rationalOrbit g (n + 1) := rfl

/-- Iterated C12 steps still commute with each lifted B3.1 projector. -/
theorem scaledProductMode_commutes_stepIter
    (mode : Block3_1.ModeBlock) (n : Nat) (x : HarmonicProductState) :
    scaledProductModeProjector mode (harmonicProductStepIter n x) =
      harmonicProductStepIter n (scaledProductModeProjector mode x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [show harmonicProductStepIter (n + 1) x =
            harmonicProductStep (harmonicProductStepIter n x) from rfl,
          show harmonicProductStepIter (n + 1)
              (scaledProductModeProjector mode x) =
            harmonicProductStep
              (harmonicProductStepIter n (scaledProductModeProjector mode x)) from rfl]
      rw [scaledProductMode_commutes_step, ih]

/-- A period established for a product state is inherited by every B3.1
projector component. -/
theorem scaledProductMode_preserves_period
    (mode : Block3_1.ModeBlock) (p : Nat) (x : HarmonicProductState)
    (hperiod : harmonicProductStepIter p x = x) :
    harmonicProductStepIter p (scaledProductModeProjector mode x) =
      scaledProductModeProjector mode x := by
  rw [← scaledProductMode_commutes_stepIter mode p x, hperiod]

/-- For an exact prime-period rational orbit, resonance is precisely the
declared divisibility test against the mode target; nonresonance is its
complement. -/
theorem primeMode_classification (mode : Block3_1.ModeBlock)
    (f : Nat → QFrac) (p : Nat) (hexact : ExactPrimePeriod f p) :
    (PrimeModeResonant mode f p ↔ p ∣ modePeriod mode) ∧
      (PrimeModeNonresonant mode f p ↔ ¬ p ∣ modePeriod mode) := by
  exact ⟨Iff.intro (fun h => h.2) (fun h => ⟨hexact, h⟩),
    Iff.intro (fun h => h.2) (fun h => ⟨hexact, h⟩)⟩

end Block4_4
