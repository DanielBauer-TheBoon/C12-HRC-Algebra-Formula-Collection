import GEO_CubeScaleRecovery

namespace GeometryGrammarV01

/-- Positive shared denominator obtained by the exact product of three
    independently represented positive denominators. -/
def commonDenominator3 (x y z : QFrac) : PositiveDenominator :=
  ⟨(x.denominator.val * y.denominator.val) * z.denominator.val,
    Nat.mul_pos (Nat.mul_pos x.denominator.property y.denominator.property)
      z.denominator.property⟩

/-- Lift three arbitrary unreduced QFrac coordinates to a shared-denominator
    rational vector. Numerators are scaled by the other two denominators. -/
def qfracTripletToVec3 (x y z : QFrac) : Vec3QFrac :=
  ⟨x.numerator * Int.ofNat (y.denominator.val * z.denominator.val),
    y.numerator * Int.ofNat (x.denominator.val * z.denominator.val),
    z.numerator * Int.ofNat (x.denominator.val * y.denominator.val),
    commonDenominator3 x y z⟩

/-- The first lifted coordinate has the same exact rational value as its input
    QFrac pair, stated by cross multiplication. -/
theorem qfracTripletToVec3_x_value (x y z : QFrac) :
    qfracSameValue ⟨(qfracTripletToVec3 x y z).xNumerator,
      (qfracTripletToVec3 x y z).denominator⟩ x := by
  simp [qfracSameValue, qfracTripletToVec3, commonDenominator3,
    Int.ofNat_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm,
    Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- The second lifted coordinate has the same exact rational value as its
    input QFrac pair, stated by cross multiplication. -/
theorem qfracTripletToVec3_y_value (x y z : QFrac) :
    qfracSameValue ⟨(qfracTripletToVec3 x y z).yNumerator,
      (qfracTripletToVec3 x y z).denominator⟩ y := by
  simp [qfracSameValue, qfracTripletToVec3, commonDenominator3,
    Int.ofNat_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm,
    Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- The third lifted coordinate has the same exact rational value as its input
    QFrac pair, stated by cross multiplication. -/
theorem qfracTripletToVec3_z_value (x y z : QFrac) :
    qfracSameValue ⟨(qfracTripletToVec3 x y z).zNumerator,
      (qfracTripletToVec3 x y z).denominator⟩ z := by
  simp [qfracSameValue, qfracTripletToVec3, commonDenominator3,
    Int.ofNat_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm,
    Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- Any three positive-denominator QFrac pairs enter the existing cube
    projection and retain its exact scale-recovery theorem. -/
theorem qfracTriplet_cubeScale_recovery (x y z : QFrac) :
    qfracSameValue
        (qfracMul (cubeProject (qfracTripletToVec3 x y z)).rho
          (cubeProject (qfracTripletToVec3 x y z)).px)
        ⟨(qfracTripletToVec3 x y z).xNumerator,
          (qfracTripletToVec3 x y z).denominator⟩ ∧
    qfracSameValue
        (qfracMul (cubeProject (qfracTripletToVec3 x y z)).rho
          (cubeProject (qfracTripletToVec3 x y z)).py)
        ⟨(qfracTripletToVec3 x y z).yNumerator,
          (qfracTripletToVec3 x y z).denominator⟩ ∧
    qfracSameValue
        (qfracMul (cubeProject (qfracTripletToVec3 x y z)).rho
          (cubeProject (qfracTripletToVec3 x y z)).pz)
        ⟨(qfracTripletToVec3 x y z).zNumerator,
          (qfracTripletToVec3 x y z).denominator⟩ := by
  exact cubeScale_recovery (qfracTripletToVec3 x y z)

end GeometryGrammarV01
