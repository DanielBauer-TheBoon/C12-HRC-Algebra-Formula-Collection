import Std

/-! Die beiden Formen sind im gleichen Bezugsrahmen adressiert.
    Die Bool-Regeln betreffen Belegung, die Int-Regeln vorzeichenbehaftete
    Werte. Es werden keine neuen Zeichen der Alpha eingeführt. -/
namespace Kombination
universe u

def lesen (a u j : Bool) : Bool := (u && !a) || j

theorem boolRueckweg (a b : Bool) :
    lesen a (a || b) (a && b) = b := by
  cases a <;> cases b <;> rfl

theorem formRueckweg {Z : Type u} (A B : Z → Bool) :
    let U := fun z => A z || B z
    let J := fun z => A z && B z
    (fun z => lesen (A z) (U z) (J z)) = B :=
  funext fun z => boolRueckweg (A z) (B z)

theorem innen (a b : Bool) (h : b = true → a = true) :
    (a || b) = a ∧ (a && b) = b := by
  cases a <;> cases b <;> simp_all

theorem gleicherTraeger :
    let a := true
    let b := false
    let b' := true
    (a || b) = (a || b') ∧ b ≠ b' ∧ (a && b) ≠ (a && b') := by decide

theorem ohneSchnitt :
    ¬ ∃ d : Bool → Bool → Bool, ∀ a b, d a (a || b) = b := by
  rintro ⟨d,h⟩
  have eq : false = true := (h true false).symm.trans (h true true)
  contradiction

theorem plusRueckweg (a b c : Int) : a + b = c ↔ b = c - a := by
  constructor
  · intro h
    rw [← h, Int.add_comm a b, Int.add_sub_cancel]
  · intro h
    rw [h, Int.add_comm, Int.sub_add_cancel]
theorem minusRueckweg (a b c : Int) : a - b = c ↔ b = a - c := by
  constructor
  · intro h
    rw [← h, Int.sub_sub_self]
  · intro h
    rw [h, Int.sub_sub_self]

def summe (p : Int × Int) := p.1 + p.2
def paarPlus (p q : Int × Int) : Int × Int := (p.1 + q.1, p.2 + q.2)

theorem additiv (p q : Int × Int) :
    summe (paarPlus p q) = summe p + summe q := by
  simp only [summe, paarPlus]
  omega

theorem nichtInjektiv :
    summe (1,0) = summe (0,1) ∧ ((1,0) : Int × Int) ≠ (0,1) := by decide

def translation (a b : Int) := a + b

/-- Linearität würde insbesondere Additivität verlangen. -/
theorem nichtLinear (a : Int) (ha : a ≠ 0) :
    ¬ ∀ x y, translation a (x+y) = translation a x + translation a y := by
  intro h
  have h0 := h 0 0
  unfold translation at h0
  omega

end Kombination

#print axioms Kombination.boolRueckweg
#print axioms Kombination.formRueckweg
#print axioms Kombination.innen
#print axioms Kombination.gleicherTraeger
#print axioms Kombination.ohneSchnitt
#print axioms Kombination.plusRueckweg
#print axioms Kombination.minusRueckweg
#print axioms Kombination.additiv
#print axioms Kombination.nichtInjektiv
#print axioms Kombination.nichtLinear
