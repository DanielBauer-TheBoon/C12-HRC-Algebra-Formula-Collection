import SixMinimum
import Window

namespace Conclusion
open Window
theorem sufficesSix : SixMinimum.Works positions 2 := by
  refine ⟨Adaptive.mark,fun obs k => lookup (trim obs) k,?_⟩
  intro w hw
  exact restore w hw

theorem exactSlots :
    positions.length = 6 ∧ (∀ j ∈ positions, j < 12) ∧ SixMinimum.Works positions 2 ∧
    ∀ js b, (∀ j ∈ js, j < 12) → SixMinimum.Works js b → b ≤ 2 → 6 ≤ js.length := by
  exact ⟨rfl, by intro i hi; simp [positions] at hi; omega, sufficesSix, SixMinimum.minimum⟩

/-- Only the original finite word problem, at most two bits for the
    aligned row. Prefix length and fixed slot count are different costs. -/
theorem roundcheck :
    (Closure.Exact Fibres.zero 2 ∧ Closure.Exact Fibres.evenShift 4 ∧
     Closure.Exact Fibres.free 5) ∧
    (Prefix.Works 4 2 ∧ ∀ n b, Prefix.Works n b → b ≤ 2 → 4 ≤ n) ∧
    SixMinimum.Works positions 2 ∧
    (∀ js b, (∀ j ∈ js, j < 12) → SixMinimum.Works js b → b ≤ 2 → 6 ≤ js.length) :=
  ⟨Adaptive.exactWidths, Adaptive.exactPrefix, sufficesSix, SixMinimum.minimum⟩
end Conclusion
