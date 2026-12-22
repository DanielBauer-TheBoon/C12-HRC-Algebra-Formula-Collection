import block_4_1.DiscreteVectorCalculus

namespace Block5_1

open GeometryGrammarV01

/-- B5.1 uses B4's exact numerator/positive-denominator carrier. -/
abbrev QFrac := GeometryGrammarV01.QFrac

/-- Exact rational-value equality by cross multiplication on positive pairs. -/
def qfracValueEq (x y : QFrac) : Prop :=
  Block4_1.qfracCrossEq x y

/-- Canonical rational image retained as an explicit comparison map. -/
def qfracCanonicalValue (x : QFrac) : Lean.Rat :=
  Block4_1.qfracToCanonicalRat x

/-- B4's canonical-image equality, kept distinct from pair equality. -/
def qfracCanonicalEq (x y : QFrac) : Prop :=
  Block4_1.qfracRationalEq x y

def qfracZero : QFrac := ⟨0, ⟨1, by decide⟩⟩

/-- Exact addition on unreduced positive-denominator pairs. -/
def qfracAdd (x y : QFrac) : QFrac :=
  ⟨x.numerator * (y.denominator.val : Int) +
      y.numerator * (x.denominator.val : Int),
    ⟨x.denominator.val * y.denominator.val,
      Nat.mul_pos x.denominator.property y.denominator.property⟩⟩

/-- Exact subtraction on unreduced positive-denominator pairs. -/
def qfracSub (x y : QFrac) : QFrac :=
  ⟨x.numerator * (y.denominator.val : Int) -
      y.numerator * (x.denominator.val : Int),
    ⟨x.denominator.val * y.denominator.val,
      Nat.mul_pos x.denominator.property y.denominator.property⟩⟩

/-- Subtraction is zero as a rational value exactly when the inputs agree. -/
theorem qfracSub_valueEq_zero (x y : QFrac) :
    qfracValueEq (qfracSub x y) qfracZero ↔ qfracValueEq x y := by
  unfold qfracValueEq qfracSub qfracZero Block4_1.qfracCrossEq
  simp only [Int.mul_one, Int.zero_mul]
  constructor
  · intro h
    have h' : x.numerator * (y.denominator.val : Int) -
        y.numerator * (x.denominator.val : Int) = 0 := by
      simpa using h
    exact Int.sub_eq_zero.mp h'
  · intro h
    simp [h]

end Block5_1
