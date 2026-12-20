import Std

/-! Die örtliche Bilanz bezieht sich auf dasselbe orientierte Trägerelement.
    Gewichte sind Zähler über einem zuvor vereinheitlichten positiven Nenner. -/
namespace Anteil

theorem traeger (a b : Nat) : max a b + min a b = a+b := by omega
theorem naht (a b : Nat) :
    a + b - 2*min a b = (a-b)+(b-a) ∧ (a + b - 2*min a b = 0 ↔ a=b) := by
  constructor
  · omega
  · constructor <;> intro h <;> omega

theorem gemeinsam (a b : Nat) :
    (min a b + (a - min a b) = a) ∧ (min a b + (b - min a b) = b) := by
  constructor <;> omega

theorem richtung (a b : Int) :
    (a + (-b) = 0 ↔ a = b) ∧ (a - b = -(b-a)) := by
  constructor
  · constructor <;> intro h <;> omega
  · omega

theorem zweiEbenen (x y z : Int) :
    (x*x+y*y) + (x*x+z*z) - x*x = x*x+y*y+z*z := by omega

theorem beispiele :
    max 4 3 + min 4 3 = 7 ∧ (4 : Int) + (-3) = 1 ∧
    27+27-9 = 45 ∧ 6+6-2=10 ∧ 5+5-1=9 := by decide

#print axioms traeger
#print axioms naht
#print axioms gemeinsam
#print axioms richtung
#print axioms zweiEbenen
#print axioms beispiele
end Anteil
