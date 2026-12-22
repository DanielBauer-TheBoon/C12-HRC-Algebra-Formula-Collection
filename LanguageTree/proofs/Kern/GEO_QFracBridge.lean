import GEO_DenominatorChar

namespace GeometryGrammarV01

/-- Positive natural denominators used by the exact fraction representation. -/
abbrev PositiveDenominator := {q : Nat // 0 < q}

/-- An unreduced exact fraction. Keeping the numerator and positive denominator
    as a pair makes the representation lossless; equivalent fractions may have
    different pairs. No rounding or normalization is performed here. -/
structure QFrac where
  numerator : Int
  denominator : PositiveDenominator
  deriving DecidableEq, Repr

/-- Convert the structured fraction to its ordered-pair representation. -/
def qfracToPair (x : QFrac) : Int × PositiveDenominator :=
  (x.numerator, x.denominator)

/-- Rebuild the structured fraction from its ordered pair. -/
def qfracFromPair (p : Int × PositiveDenominator) : QFrac :=
  ⟨p.1, p.2⟩

theorem qfracFromPair_toPair (x : QFrac) :
    qfracFromPair (qfracToPair x) = x := by
  cases x
  rfl

theorem qfracToPair_fromPair (p : Int × PositiveDenominator) :
    qfracToPair (qfracFromPair p) = p := by
  cases p
  rfl

/-- Exact remainder/denominator encoding for a nonnegative rational numerator.
    `whole` and `offset` retain the Euclidean quotient and remainder. -/
structure SlideCode where
  whole : Nat
  offset : Nat
  denominator : PositiveDenominator
  offset_lt_denominator : offset < denominator.val
  deriving DecidableEq, Repr

/-- Encode `numerator / denominator` as quotient plus rational slide remainder. -/
def encodeSlide (numerator : Nat) (denominator : PositiveDenominator) : SlideCode :=
  { whole := numerator / denominator.val
    offset := numerator % denominator.val
    denominator := denominator
    offset_lt_denominator := Nat.mod_lt _ denominator.property }

/-- Decode a slide without reducing or rounding its fraction pair. -/
def decodeSlide (s : SlideCode) : QFrac :=
  ⟨Int.ofNat (s.whole * s.denominator.val + s.offset), s.denominator⟩

/-- Euclidean quotient/remainder encoding is exactly invertible at pair level. -/
theorem decodeSlide_encodeSlide (numerator : Nat)
    (denominator : PositiveDenominator) :
    decodeSlide (encodeSlide numerator denominator) =
      ⟨Int.ofNat numerator, denominator⟩ := by
  apply congrArg (fun z : Int => (⟨z, denominator⟩ : QFrac))
  apply congrArg Int.ofNat
  dsimp [decodeSlide, encodeSlide]
  calc
    numerator / denominator.val * denominator.val + numerator % denominator.val =
        numerator % denominator.val + denominator.val * (numerator / denominator.val) := by
          rw [Nat.mul_comm (numerator / denominator.val) denominator.val, Nat.add_comm]
    _ = numerator := Nat.mod_add_div numerator denominator.val

/-- The five odd denominators selected for the slide examples. -/
inductive OddSlideDenominator where
  | three
  | five
  | seven
  | nine
  | eleven
  deriving DecidableEq, Repr

def OddSlideDenominator.value : OddSlideDenominator → Nat
  | .three => 3
  | .five => 5
  | .seven => 7
  | .nine => 9
  | .eleven => 11

theorem oddSlideDenominator_pos (k : OddSlideDenominator) :
    0 < k.value := by
  cases k <;> decide

def oddSlide (k : OddSlideDenominator) : SlideCode :=
  encodeSlide 4 ⟨k.value, oddSlideDenominator_pos k⟩

theorem oddSlide_three : oddSlide .three =
    ⟨1, 1, ⟨3, by decide⟩, by decide⟩ := by decide

theorem oddSlide_five : oddSlide .five =
    ⟨0, 4, ⟨5, by decide⟩, by decide⟩ := by decide

theorem oddSlide_seven : oddSlide .seven =
    ⟨0, 4, ⟨7, by decide⟩, by decide⟩ := by decide

theorem oddSlide_nine : oddSlide .nine =
    ⟨0, 4, ⟨9, by decide⟩, by decide⟩ := by decide

theorem oddSlide_eleven : oddSlide .eleven =
    ⟨0, 4, ⟨11, by decide⟩, by decide⟩ := by decide

/-- Each selected slide decodes exactly to the unreduced fraction `4/k`. -/
theorem oddSlide_decode_exact (k : OddSlideDenominator) :
    decodeSlide (oddSlide k) =
      ⟨Int.ofNat 4, ⟨k.value, oddSlideDenominator_pos k⟩⟩ := by
  exact decodeSlide_encodeSlide 4 ⟨k.value, oddSlideDenominator_pos k⟩

end GeometryGrammarV01
