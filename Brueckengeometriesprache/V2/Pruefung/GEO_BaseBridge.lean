import Lean

namespace GeometryGrammarV01

/-- The integer grid used by a base-`b` expansion with `places` digits. -/
def baseGrid (b places : Nat) : Nat := b ^ places

/-- The least common integer grid for the selected decimal and duodecimal precisions. -/
def decimalDuodecimalBridge (decimalPlaces duodecimalPlaces : Nat) : Nat :=
  Nat.lcm (baseGrid 10 decimalPlaces) (baseGrid 12 duodecimalPlaces)

/-- Both finite base grids embed exactly into the common bridge grid. -/
theorem decimal_grid_divides_bridge (n m : Nat) :
    baseGrid 10 n ∣ decimalDuodecimalBridge n m := by
  exact Nat.dvd_lcm_left _ _

theorem duodecimal_grid_divides_bridge (n m : Nat) :
    baseGrid 12 m ∣ decimalDuodecimalBridge n m := by
  exact Nat.dvd_lcm_right _ _

/-- Any integer grid containing both selected base grids contains their bridge. -/
theorem bridge_divides_any_common_grid (n m q : Nat)
    (h10 : baseGrid 10 n ∣ q) (h12 : baseGrid 12 m ∣ q) :
    decimalDuodecimalBridge n m ∣ q := by
  exact Nat.lcm_dvd h10 h12

/-- At one place in each base, the exact common raster has 60 cells. -/
theorem one_place_bridge_is_60 : decimalDuodecimalBridge 1 1 = 60 := by
  decide

/-- A denominator is terminating in base `b` exactly when it divides some finite base grid.
    The rational is assumed to be reduced by the caller when this predicate is used
    as a rational-expansion criterion. -/
def terminatesInBase (denominator base : Nat) : Prop :=
  0 < denominator ∧ ∃ places : Nat, denominator ∣ baseGrid base places

end GeometryGrammarV01
