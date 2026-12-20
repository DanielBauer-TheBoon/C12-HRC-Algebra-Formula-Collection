import Std
namespace Belegung
def zaehle (b : Bool) : Nat := if b then 1 else 0
theorem mehrheit (a b : Bool) :
    let m := zaehle a + zaehle b
    m = zaehle (a || b) + zaehle (a && b) ∧ m ≤ 2 ∧
    (m = 2 ↔ (a && b) = true) ∧ (m > 0 ↔ (a || b) = true) := by
  cases a <;> cases b <;> decide
theorem rueck (a b : Bool) :
    let m := zaehle a + zaehle b
    (decide (m - zaehle a = 1)) = b := by
  cases a <;> cases b <;> decide
theorem zulaessig (a : Bool) (m : Nat) :
    (∃ b : Bool, m = zaehle a + zaehle b) ↔ zaehle a ≤ m ∧ m ≤ zaehle a + 1 := by
  constructor
  · rintro ⟨b,rfl⟩
    cases b <;> simp [zaehle]
  · intro h
    by_cases h0 : m = zaehle a
    · exact ⟨false, by simpa [zaehle] using h0⟩
    · refine ⟨true, ?_⟩
      change m = zaehle a + 1
      omega
theorem gegen (a b c : Int) : 4*c = 4*a - 3*b ↔ 3*b = 4*(a-c) := by
  rw [Int.mul_sub]
  have grund (x y z : Int) (h : x = y - z) : z = y - x := by
    have r : z + x = y := by rw [Int.add_comm, h, Int.sub_add_cancel]
    exact (Int.add_sub_cancel z x).symm.trans (congrArg (fun t => t - x) r)
  exact ⟨grund _ _ _, grund _ _ _⟩
#print axioms mehrheit
#print axioms rueck
#print axioms zulaessig
#print axioms gegen
end Belegung
