import GEO_CubicDecomposition

/-! Die Seitenlänge zählt Einheitszellen. Eine Eckzelle zählt einmal
    zur Schale, aber mit drei Einheitsquadraten zur Außenfläche.
    Seitenlängen 0 und 1 werden getrennt von n = k + 2 behandelt. -/
namespace Wuerfelzahl
open GeometryGrammarV01

theorem leer :
    cubeCellCount 0 = 0 ∧ cubeShellCellCount 0 = 0 ∧
    cubeExteriorFaceCount 0 = 0 := by decide

theorem einzeln :
    cubeCellCount 1 = 1 ∧ cubeShellCellCount 1 = 1 ∧
    cubeExteriorFaceCount 1 = 6 := by decide

theorem schichten (n : Nat) :
    n * n^2 = cubeCellCount n := by
  rw [cubeCellCount, Nat.mul_comm]
  rfl

/-- Zellzahlen nach Kern, Flächeninneren, Kanteninneren und Ecken. -/
theorem zellen (k : Nat) :
    cubeCellCount (k+2) = k^3 + 6*k^2 + 12*k + 8 := by
  simp only [cubeCellCount, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one,
    Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  simp only [← Nat.mul_assoc]
  omega

theorem schale (k : Nat) :
    cubeShellCellCount (k+2) = 6*k^2 + 12*k + 8 := by
  rw [cubeShellCellCount, zellen, Nat.add_sub_cancel, cubeCellCount]
  omega

theorem aussen (k : Nat) :
    cubeExteriorFaceCount (k+2) = 6*k^2 + 2*(12*k) + 3*8 := by
  simp only [cubeExteriorFaceCount, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one,
    Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  simp only [← Nat.mul_assoc]
  omega

theorem sechzehn :
    cubeCellCount 16 = 2744 + 1176 + 168 + 8 ∧
    cubeCellCount 16 = 4096 ∧ cubeShellCellCount 16 = 1352 ∧
    cubeExteriorFaceCount 16 = 1536 := by decide

end Wuerfelzahl

#print axioms Wuerfelzahl.leer
#print axioms Wuerfelzahl.einzeln
#print axioms Wuerfelzahl.schichten
#print axioms Wuerfelzahl.zellen
#print axioms Wuerfelzahl.schale
#print axioms Wuerfelzahl.aussen
#print axioms Wuerfelzahl.sechzehn
