import GEO_CommonDenom

namespace GeometryGrammarV01

/-- Three integer coordinates for one sector on the shared numerator grid. -/
structure ObserverSector3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

/-- A point stored in the grid used by the folded center. -/
structure ObserverPoint3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

/-- Twelve three-dimensional sector values over one positive denominator. -/
structure ObserverRing12 where
  sectors : Fin 12 → ObserverSector3
  denominator : PositiveDenominator

/-- External thirteenth observer data. The fold retains the twelve-sector
    center and removes this external coordinate. -/
structure ObserverState13 where
  ring : ObserverRing12
  externalObserver : Vec3QFrac

/-- Sum of twelve integer sector numerators, written out to keep the kernel
    independent of finite-sum libraries. -/
def observerSum12 (x : Fin 12 → Int) : Int :=
  x 0 + x 1 + x 2 + x 3 + x 4 + x 5 +
    x 6 + x 7 + x 8 + x 9 + x 10 + x 11

/-- Twelve copies of an integer grid translation. -/
def repeat12 (d : Int) : Int :=
  d + d + d + d + d + d + d + d + d + d + d + d

/-- Exact componentwise mean as a shared-denominator vector. Each component
    is the unreduced QFrac pair `sum(sector coordinates)/(12D)`. -/
def observerRingMean (r : ObserverRing12) : Vec3QFrac :=
  ⟨observerSum12 (fun i => (r.sectors i).x),
    observerSum12 (fun i => (r.sectors i).y),
    observerSum12 (fun i => (r.sectors i).z),
    ⟨12 * r.denominator.val,
      Nat.mul_pos (by decide) r.denominator.property⟩⟩

/-- Translate all twelve sector values by the same three-dimensional grid
    displacement. -/
def observerRingShift (r : ObserverRing12) (d : ObserverPoint3) : ObserverRing12 :=
  ⟨fun i => ⟨(r.sectors i).x + d.x, (r.sectors i).y + d.y,
      (r.sectors i).z + d.z⟩, r.denominator⟩

/-- The 13-to-1 fold: discard the external observer and retain the componentwise
    exact mean of the twelve sectors. -/
def observerFold13to1 (s : ObserverState13) : Vec3QFrac :=
  observerRingMean s.ring

/-- The folded center has the exact denominator `12D`. -/
theorem observerRingMean_denominator (r : ObserverRing12) :
    (observerRingMean r).denominator.val = 12 * r.denominator.val := by
  rfl

/-- The folded result is independent of the external thirteenth observer. -/
theorem observerFold_external_redundant (r : ObserverRing12)
    (o₁ o₂ : Vec3QFrac) :
    observerFold13to1 ⟨r, o₁⟩ = observerFold13to1 ⟨r, o₂⟩ := by
  rfl

/-- The mean numerator changes by twelve copies of a common sector shift. -/
theorem observerSum12_shift (x : Fin 12 → Int) (d : Int) :
    observerSum12 (fun i => x i + d) = observerSum12 x + repeat12 d := by
  simp [observerSum12, repeat12, Int.add_assoc, Int.add_left_comm, Int.add_comm]

/-- Each folded coordinate changes by twelve copies of its sector-grid shift. -/
theorem observerRingMean_shift_numerators (r : ObserverRing12)
    (d : ObserverPoint3) :
    (observerRingMean (observerRingShift r d)).xNumerator =
        (observerRingMean r).xNumerator + repeat12 d.x ∧
    (observerRingMean (observerRingShift r d)).yNumerator =
        (observerRingMean r).yNumerator + repeat12 d.y ∧
    (observerRingMean (observerRingShift r d)).zNumerator =
        (observerRingMean r).zNumerator + repeat12 d.z := by
  exact ⟨observerSum12_shift (fun i => (r.sectors i).x) d.x,
    observerSum12_shift (fun i => (r.sectors i).y) d.y,
    observerSum12_shift (fun i => (r.sectors i).z) d.z⟩

/-- A local observer switch on one shared exact rational grid. -/
def localObserverSwitch (u z0 : Int) (denominator : PositiveDenominator) : QFrac :=
  ⟨u - z0, denominator⟩

/-- Integer subtraction is unchanged when both operands receive a common
    additive shift. -/
theorem intDifference_global_shift (u z d : Int) :
    (u + d) - (z + d) = u - z := by
  calc
    (u + d) - (z + d) = u + (d - (z + d)) := by rw [Int.add_sub_assoc]
    _ = u + -z := by
      rw [Int.sub_eq_add_neg, Int.neg_add]
      rw [Int.add_left_comm d (-z) (-d)]
      rw [Int.add_comm d (-d), Int.add_left_neg]
      simp [Int.add_zero]
    _ = u - z := by rw [Int.sub_eq_add_neg]

/-- A global translation of both the state and the center leaves the local
    observer difference exactly unchanged as an unreduced pair. -/
theorem localObserverSwitch_global_shift (u z0 dz : Int)
    (denominator : PositiveDenominator) :
    localObserverSwitch (u + dz) (z0 + dz) denominator =
      localObserverSwitch u z0 denominator := by
  simp [localObserverSwitch, intDifference_global_shift]

/-- The two-center balance identity on a shared exact grid. -/
theorem localObserverSwitch_two_center_balance (u zA zB : Int)
    (denominator : PositiveDenominator) :
    (localObserverSwitch u zA denominator).numerator -
      (localObserverSwitch u zB denominator).numerator = zB - zA := by
  simp only [localObserverSwitch, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  calc
    u + -zA + (-u + zB) = zB + (u + -u + -zA) := by
      simp [Int.add_assoc, Int.add_left_comm, Int.add_comm]
    _ = zB + -zA := by
      rw [Int.add_comm u (-u), Int.add_left_neg, Int.zero_add]

/-- Lift a point from the sector grid to the folded-center grid, whose scale is
    twelve times finer. -/
def observerPointToFoldGrid (u : ObserverPoint3) : ObserverPoint3 :=
  ⟨repeat12 u.x, repeat12 u.y, repeat12 u.z⟩

/-- Translate a point on the expanded `12D` grid by the same twelvefold
    displacement as the folded center. -/
def observerFoldGridTranslate (u d : ObserverPoint3) : ObserverPoint3 :=
  ⟨repeat12 u.x + repeat12 d.x, repeat12 u.y + repeat12 d.y,
    repeat12 u.z + repeat12 d.z⟩

/-- Subtract the folded center from a point represented on the same `12D` grid. -/
def observerFoldLocalVector (u : ObserverPoint3) (r : ObserverRing12) : Vec3QFrac :=
  let center := observerRingMean r
  ⟨u.x - center.xNumerator, u.y - center.yNumerator,
    u.z - center.zNumerator, center.denominator⟩

/-- A common translation of all sectors and the point on the expanded grid
    leaves the local vector exactly unchanged. -/
theorem observerFoldLocalVector_global_shift (u : ObserverPoint3)
    (r : ObserverRing12) (d : ObserverPoint3) :
    observerFoldLocalVector (observerFoldGridTranslate u d)
      (observerRingShift r d) = observerFoldLocalVector
        (observerPointToFoldGrid u) r := by
  have hmean := observerRingMean_shift_numerators r d
  rcases hmean with ⟨hx, hy, hz⟩
  dsimp [observerFoldLocalVector, observerFoldGridTranslate, observerPointToFoldGrid]
  rw [hx, hy, hz]
  simp [observerRingMean, observerRingShift, intDifference_global_shift]

/-- Apply the exact cube scale code to the local observer state after folding. -/
def observerLocalScaleCode (u : ObserverPoint3) (r : ObserverRing12) : CubeScaleCode :=
  cubeProject (observerFoldLocalVector (observerPointToFoldGrid u) r)

/-- The pair `(rho, p(u - center))` retains all three local coordinates through
    the existing exact cube scale-recovery theorem. -/
theorem observerLocalScale_recovery (u : ObserverPoint3) (r : ObserverRing12) :
    qfracSameValue
        (qfracMul (observerLocalScaleCode u r).rho (observerLocalScaleCode u r).px)
        ⟨(observerFoldLocalVector (observerPointToFoldGrid u) r).xNumerator,
          (observerFoldLocalVector (observerPointToFoldGrid u) r).denominator⟩ ∧
    qfracSameValue
        (qfracMul (observerLocalScaleCode u r).rho (observerLocalScaleCode u r).py)
        ⟨(observerFoldLocalVector (observerPointToFoldGrid u) r).yNumerator,
          (observerFoldLocalVector (observerPointToFoldGrid u) r).denominator⟩ ∧
    qfracSameValue
        (qfracMul (observerLocalScaleCode u r).rho (observerLocalScaleCode u r).pz)
        ⟨(observerFoldLocalVector (observerPointToFoldGrid u) r).zNumerator,
          (observerFoldLocalVector (observerPointToFoldGrid u) r).denominator⟩ := by
  exact cubeScale_recovery (observerFoldLocalVector (observerPointToFoldGrid u) r)

end GeometryGrammarV01
