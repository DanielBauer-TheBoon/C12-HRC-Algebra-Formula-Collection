import Lean
import GEO_QFracBridge
import block_2_1.FiniteCarriers

namespace Block3_1

/-- SPECIFIED: a finite family of rational invariant blocks for the cyclic shift.
The labels correspond to the rational cyclotomic factors of `X^12 - 1`. -/
inductive ModeBlock where
  | constant
  | order2
  | order3
  | order4
  | order6
  | order12
  deriving DecidableEq, Repr

/-- SPECIFIED: exact integer coefficient at each shift power for the six scaled
rational block projectors. All normalized projectors have common denominator 12. -/
def modeCoefficient : ModeBlock → Fin 12 → Int
  | .constant, _ => 1
  | .order2, j => if j.val % 2 = 0 then 1 else -1
  | .order3, j => if j.val % 3 = 0 then 2 else -1
  | .order4, j =>
      if j.val % 4 = 0 then 2 else if j.val % 4 = 2 then -2 else 0
  | .order6, j =>
      if j.val % 6 = 0 then 2 else if j.val % 6 = 1 then 1 else
      if j.val % 6 = 2 then -1 else if j.val % 6 = 3 then -2 else
      if j.val % 6 = 4 then -1 else 1
  | .order12, j =>
      if j.val % 12 = 0 then 4 else if j.val % 12 = 2 then 2 else
      if j.val % 12 = 4 then -2 else if j.val % 12 = 6 then -4 else
      if j.val % 12 = 8 then -2 else if j.val % 12 = 10 then 2 else 0

/-- PROVED: the six integer coefficient rows add to twelve times the identity
coefficient in the cyclic group algebra. -/
theorem modeCoefficient_sum (j : Fin 12) :
    modeCoefficient .constant j + modeCoefficient .order2 j +
      modeCoefficient .order3 j + modeCoefficient .order4 j +
      modeCoefficient .order6 j + modeCoefficient .order12 j =
        if j.val = 0 then 12 else 0 := by
  have hv : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨
      j.val = 4 ∨ j.val = 5 ∨ j.val = 6 ∨ j.val = 7 ∨
      j.val = 8 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 11 := by omega
  rcases hv with h | h | h | h | h | h | h | h | h | h | h | h
  · have hj : j = (⟨0, by decide⟩ : Fin 12) := Fin.ext h
    subst j
    decide
  · have hj : j = (⟨1, by decide⟩ : Fin 12) := Fin.ext h
    subst j
    decide
  · have hj : j = (⟨2, by decide⟩ : Fin 12) := Fin.ext h
    subst j
    decide
  · have hj : j = (⟨3, by decide⟩ : Fin 12) := Fin.ext h
    subst j
    decide
  · have hj : j = (⟨4, by decide⟩ : Fin 12) := Fin.ext h
    subst j
    decide
  · have hj : j = (⟨5, by decide⟩ : Fin 12) := Fin.ext h
    subst j
    decide
  · have hj : j = (⟨6, by decide⟩ : Fin 12) := Fin.ext h
    subst j
    decide
  · have hj : j = (⟨7, by decide⟩ : Fin 12) := Fin.ext h
    subst j
    decide
  · have hj : j = (⟨8, by decide⟩ : Fin 12) := Fin.ext h
    subst j
    decide
  · have hj : j = (⟨9, by decide⟩ : Fin 12) := Fin.ext h
    subst j
    decide
  · have hj : j = (⟨10, by decide⟩ : Fin 12) := Fin.ext h
    subst j
    decide
  · have hj : j = (⟨11, by decide⟩ : Fin 12) := Fin.ext h
    subst j
    decide

/-- SPECIFIED: exact coefficient type inherited from the canonical unreduced
integer/positive-denominator fraction representation. -/
abbrev ModeCoefficient := GeometryGrammarV01.QFrac

/-- SPECIFIED: a finite mode state stored as integer numerators over one shared
positive denominator, with the original QFrac pair retained at every site. -/
structure FractionScaledModeState where
  denominator : GeometryGrammarV01.PositiveDenominator
  numerator : Block2_1.CycleState

/-- SPECIFIED: the exact QFrac value at one site of a common-denominator mode state. -/
def FractionScaledModeState.at (x : FractionScaledModeState) (i : Fin 12) : ModeCoefficient :=
  ⟨x.numerator i, x.denominator⟩

/-- SPECIFIED: embed an integer cycle state with unit denominator. -/
def FractionScaledModeState.ofInt (x : Block2_1.CycleState) : FractionScaledModeState :=
  ⟨⟨1, by decide⟩, x⟩

/-- SPECIFIED: an integer matrix acting on the finite ring state carrier. -/
abbrev ModeMatrix := Fin 12 → Fin 12 → Int

/-- SPECIFIED: apply an integer matrix by exact finite summation. -/
def applyModeMatrix (A : ModeMatrix) (x : Block2_1.CycleState) : Block2_1.CycleState :=
  fun i => sumFinInt 12 (fun j => A i j * x j)

/-- SPECIFIED: compose two mode matrices by finite matrix multiplication. -/
def modeMatrixProduct (A B : ModeMatrix) : ModeMatrix :=
  fun i k => sumFinInt 12 (fun j => A i j * B j k)

/-- PROVED: finite integer sums preserve right multiplication. -/
theorem sumFinInt_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    sumFinInt n (fun i => f i * c) = sumFinInt n f * c := by
  calc
    sumFinInt n (fun i => f i * c) = sumFinInt n (fun i => c * f i) := by
      congr 1
      funext i
      exact Int.mul_comm (f i) c
    _ = c * sumFinInt n f := sumFinInt_int_mul_left n c f
    _ = sumFinInt n f * c := Int.mul_comm _ _

/-- PROVED: matrix application respects matrix composition. -/
theorem applyModeMatrix_product (A B : ModeMatrix) (x : Block2_1.CycleState) :
    applyModeMatrix A (applyModeMatrix B x) =
      applyModeMatrix (modeMatrixProduct A B) x := by
  funext i
  unfold applyModeMatrix modeMatrixProduct
  calc
    sumFinInt 12 (fun j => A i j * sumFinInt 12 (fun k => B j k * x k)) =
        sumFinInt 12 (fun j => sumFinInt 12 (fun k => (A i j * B j k) * x k)) := by
      apply congrArg (sumFinInt 12)
      funext j
      rw [← sumFinInt_int_mul_left]
      apply congrArg (sumFinInt 12)
      funext k
      exact (Int.mul_assoc _ _ _).symm
    _ = sumFinInt 12 (fun k => sumFinInt 12 (fun j => (A i j * B j k) * x k)) :=
      sumFinInt_swap 12 12 (fun j k => (A i j * B j k) * x k)
    _ = sumFinInt 12 (fun k => sumFinInt 12 (fun j => A i j * B j k) * x k) := by
      apply congrArg (sumFinInt 12)
      funext k
      exact sumFinInt_mul_right 12 (fun j => A i j * B j k) (x k)

/-- SPECIFIED: the cyclic offset from row `i` to column `j`. -/
def modeOffset (i j : Fin 12) : Fin 12 :=
  ⟨(j.val + 12 - i.val) % 12, Nat.mod_lt _ (by decide)⟩

/-- SPECIFIED: the explicit rational cyclotomic block matrix. -/
def modeMatrixEntry (k : ModeBlock) : ModeMatrix :=
  fun i j => modeCoefficient k (modeOffset i j)

/-- PROVED: the offset vanishes exactly on the matrix diagonal. -/
theorem modeOffset_zero_iff (i j : Fin 12) :
    (modeOffset i j).val = 0 ↔ i = j := by
  constructor
  · intro h
    apply Fin.ext
    change i.val = j.val
    change (j.val + 12 - i.val) % 12 = 0 at h
    omega
  · intro h
    subst j
    change (i.val + 12 - i.val) % 12 = 0
    omega

/-- PROVED: the six coefficient matrices sum to twelve times the identity matrix. -/
theorem modeMatrix_reconstruction (i j : Fin 12) :
    modeMatrixEntry .constant i j + modeMatrixEntry .order2 i j +
      modeMatrixEntry .order3 i j + modeMatrixEntry .order4 i j +
      modeMatrixEntry .order6 i j + modeMatrixEntry .order12 i j =
        if i = j then 12 else 0 := by
  simp only [modeMatrixEntry, modeCoefficient_sum, modeOffset_zero_iff]

/-- PROVED: each coefficient matrix is idempotent at scale 12. -/
theorem modeMatrix_idempotent (k : ModeBlock) :
    ∀ i j, modeMatrixProduct (modeMatrixEntry k) (modeMatrixEntry k) i j =
      12 * modeMatrixEntry k i j := by
  cases k <;> decide

/-- PROVED: distinct rational block matrices are pairwise orthogonal. -/
theorem modeMatrix_orthogonal {k l : ModeBlock} (h : k ≠ l) :
    ∀ i j, modeMatrixProduct (modeMatrixEntry k) (modeMatrixEntry l) i j = 0 := by
  cases k <;> cases l <;> simp_all <;> decide

/-- SPECIFIED: a finite permutation matrix for a map on the 12-ring. -/
def modeDeltaMatrix (f : Fin 12 → Fin 12) : ModeMatrix :=
  fun i j => if j = f i then 1 else 0

/-- SPECIFIED: integer scalar multiplication of a mode matrix. -/
def modeMatrixScale (c : Int) (A : ModeMatrix) : ModeMatrix :=
  fun i j => c * A i j

/-- SPECIFIED: entrywise subtraction of two mode matrices. -/
def modeMatrixSub (A B : ModeMatrix) : ModeMatrix :=
  fun i j => A i j - B i j

/-- SPECIFIED: shift, inverse shift, identity, and cycle Laplacian matrices. -/
def cycleShiftMatrix : ModeMatrix := modeDeltaMatrix Block2_1.cycleSucc
def cycleShiftInvMatrix : ModeMatrix := modeDeltaMatrix Block2_1.cyclePred
def cycleIdentityMatrix : ModeMatrix := modeDeltaMatrix id
def cycleLaplacianMatrix : ModeMatrix :=
  modeMatrixSub (modeMatrixSub (modeMatrixScale 2 cycleIdentityMatrix)
    cycleShiftInvMatrix) cycleShiftMatrix

/-- PROVED: entrywise equal matrices have equal actions. -/
theorem applyModeMatrix_congr {A B : ModeMatrix} (h : ∀ i j, A i j = B i j)
    (x : Block2_1.CycleState) : applyModeMatrix A x = applyModeMatrix B x := by
  funext i
  apply congrArg (sumFinInt 12)
  funext j
  rw [h]

/-- PROVED: matrix subtraction acts as subtraction of states. -/
theorem applyModeMatrix_sub (A B : ModeMatrix) (x : Block2_1.CycleState) :
    applyModeMatrix (modeMatrixSub A B) x =
      fun i => applyModeMatrix A x i - applyModeMatrix B x i := by
  funext i
  simp [applyModeMatrix, modeMatrixSub, sumFinInt_sub, Int.sub_mul]

/-- PROVED: matrix scaling acts as pointwise integer scaling. -/
theorem applyModeMatrix_scale (c : Int) (A : ModeMatrix) (x : Block2_1.CycleState) :
    applyModeMatrix (modeMatrixScale c A) x = fun i => c * applyModeMatrix A x i := by
  funext i
  change sumFinInt 12 (fun j => (c * A i j) * x j) =
    c * sumFinInt 12 (fun j => A i j * x j)
  calc
    sumFinInt 12 (fun j => (c * A i j) * x j) =
        sumFinInt 12 (fun j => c * (A i j * x j)) := by
      apply congrArg (sumFinInt 12)
      funext j
      exact Int.mul_assoc _ _ _
    _ = c * sumFinInt 12 (fun j => A i j * x j) := sumFinInt_int_mul_left 12 c _

/-- PROVED: a permutation matrix acts by the named finite map. -/
theorem applyModeMatrix_delta (f : Fin 12 → Fin 12) (x : Block2_1.CycleState) :
    applyModeMatrix (modeDeltaMatrix f) x = fun i => x (f i) := by
  funext i
  unfold applyModeMatrix modeDeltaMatrix
  have hfun : (fun j : Fin 12 => (if j = f i then (1 : Int) else 0) * x j) =
      (fun j => if j = f i then x j else 0) := by
    funext j
    by_cases h : j = f i <;> simp [h]
  rw [hfun, sumFinInt_singleton]

/-- PROVED: the shift matrix action is Block 2's cyclic successor operator. -/
theorem cycleShiftMatrix_apply (x : Block2_1.CycleState) :
    applyModeMatrix cycleShiftMatrix x = Block2_1.cycleShift x := by
  funext i
  exact congrFun (applyModeMatrix_delta Block2_1.cycleSucc x) i

/-- PROVED: the inverse shift matrix action is Block 2's cyclic predecessor. -/
theorem cycleShiftInvMatrix_apply (x : Block2_1.CycleState) :
    applyModeMatrix cycleShiftInvMatrix x = Block2_1.cycleShiftInv x := by
  funext i
  exact congrFun (applyModeMatrix_delta Block2_1.cyclePred x) i

/-- PROVED: the identity matrix acts identically. -/
theorem cycleIdentityMatrix_apply (x : Block2_1.CycleState) :
    applyModeMatrix cycleIdentityMatrix x = x := by
  funext i
  exact congrFun (applyModeMatrix_delta id x) i

/-- PROVED: the finite matrix Laplacian is Block 2's cycle Laplacian. -/
theorem cycleLaplacianMatrix_apply (x : Block2_1.CycleState) :
    applyModeMatrix cycleLaplacianMatrix x = Block2_1.cycleLaplacian x := by
  rw [cycleLaplacianMatrix, applyModeMatrix_sub, applyModeMatrix_sub,
      applyModeMatrix_scale, cycleIdentityMatrix_apply,
      cycleShiftInvMatrix_apply, cycleShiftMatrix_apply]
  funext i
  rw [Block2_1.cycleLaplacian_formula]
  simp [Block2_1.cycleLaplacian, Block2_1.cycleDifference,
    Block2_1.cycleShift, Block2_1.cycleShiftInv]
  omega

/-- PROVED: each rational block matrix commutes with the 12-cycle shift. -/
theorem modeMatrix_commutes_shift (k : ModeBlock) :
    ∀ i j, modeMatrixProduct (modeMatrixEntry k) cycleShiftMatrix i j =
      modeMatrixProduct cycleShiftMatrix (modeMatrixEntry k) i j := by
  cases k <;> decide

/-- PROVED: each rational block matrix commutes with the cycle Laplacian. -/
theorem modeMatrix_commutes_laplacian (k : ModeBlock) :
    ∀ i j, modeMatrixProduct (modeMatrixEntry k) cycleLaplacianMatrix i j =
      modeMatrixProduct cycleLaplacianMatrix (modeMatrixEntry k) i j := by
  cases k <;> decide

/-- SPECIFIED: the six scaled block projector numerators, represented by
integer matrices on `Fin 12 → Int`. -/
def scaledModeProjector (k : ModeBlock) (x : Block2_1.CycleState) : Block2_1.CycleState :=
  applyModeMatrix (modeMatrixEntry k) x

/-- SPECIFIED: apply the normalized block projector by retaining its exact
integer numerator and multiplying the shared positive denominator by 12. -/
def modeProjector (k : ModeBlock) (x : FractionScaledModeState) : FractionScaledModeState :=
  ⟨⟨12 * x.denominator.val, Nat.mul_pos (by decide) x.denominator.property⟩,
    scaledModeProjector k x.numerator⟩

/-- SPECIFIED: equality of exact QFrac values by cross multiplication, without
requiring pair normalization or quotient-field operations. -/
def sameModeCoefficientValue (a b : ModeCoefficient) : Prop :=
  a.numerator * Int.ofNat b.denominator.val =
    b.numerator * Int.ofNat a.denominator.val

/-- SPECIFIED: sum the six integer-scaled block components at a ring site. -/
def scaledModeSum (x : Block2_1.CycleState) : Block2_1.CycleState := fun i =>
  scaledModeProjector .constant x i + scaledModeProjector .order2 x i +
  scaledModeProjector .order3 x i + scaledModeProjector .order4 x i +
  scaledModeProjector .order6 x i + scaledModeProjector .order12 x i

/-- PROVED: the six scaled rational block projectors reconstruct twelve times
an integer-valued state exactly. -/
theorem scaledMode_reconstruction (x : Block2_1.CycleState) :
    scaledModeSum x = fun i => (12 : Int) * x i := by
  funext i
  change
    sumFinInt 12 (fun j => modeMatrixEntry .constant i j * x j) +
    sumFinInt 12 (fun j => modeMatrixEntry .order2 i j * x j) +
    sumFinInt 12 (fun j => modeMatrixEntry .order3 i j * x j) +
    sumFinInt 12 (fun j => modeMatrixEntry .order4 i j * x j) +
    sumFinInt 12 (fun j => modeMatrixEntry .order6 i j * x j) +
    sumFinInt 12 (fun j => modeMatrixEntry .order12 i j * x j) =
    (12 : Int) * x i
  rw [← sumFinInt_add, ← sumFinInt_add, ← sumFinInt_add,
      ← sumFinInt_add, ← sumFinInt_add]
  calc
    sumFinInt 12 (fun j => modeMatrixEntry .constant i j * x j +
        modeMatrixEntry .order2 i j * x j + modeMatrixEntry .order3 i j * x j +
        modeMatrixEntry .order4 i j * x j + modeMatrixEntry .order6 i j * x j +
        modeMatrixEntry .order12 i j * x j) =
      sumFinInt 12 (fun j => (modeMatrixEntry .constant i j + modeMatrixEntry .order2 i j +
        modeMatrixEntry .order3 i j + modeMatrixEntry .order4 i j +
        modeMatrixEntry .order6 i j + modeMatrixEntry .order12 i j) * x j) := by
      apply congrArg (sumFinInt 12)
      funext j
      simp only [Int.add_mul]
    _ = sumFinInt 12 (fun j => (if i = j then (12 : Int) else 0) * x j) := by
      apply congrArg (sumFinInt 12)
      funext j
      rw [modeMatrix_reconstruction]
    _ = (12 : Int) * x i := by
      have hfun : (fun j : Fin 12 => (if i = j then (12 : Int) else 0) * x j) =
      (fun j => if j = i then (12 : Int) * x j else 0) := by
        funext j
        by_cases h : i = j
        · subst j
          simp
        · have hji : j ≠ i := fun hj => h hj.symm
          simp [h, hji]
      rw [hfun, sumFinInt_singleton]

/-- PROVED: each normalized block projector is idempotent in the exact
integer-scaled form `P̃ₖ ∘ P̃ₖ = 12 P̃ₖ`. -/
theorem scaledMode_idempotent (k : ModeBlock) (x : Block2_1.CycleState) :
    scaledModeProjector k (scaledModeProjector k x) =
      fun i => (12 : Int) * scaledModeProjector k x i := by
  change applyModeMatrix (modeMatrixEntry k) (applyModeMatrix (modeMatrixEntry k) x) = _
  rw [applyModeMatrix_product]
  have hmatrix : modeMatrixProduct (modeMatrixEntry k) (modeMatrixEntry k) =
      fun i j => 12 * modeMatrixEntry k i j := by
    funext i j
    exact modeMatrix_idempotent k i j
  rw [hmatrix]
  funext i
  change sumFinInt 12 (fun j => (12 * modeMatrixEntry k i j) * x j) =
      12 * sumFinInt 12 (fun j => modeMatrixEntry k i j * x j)
  rw [← sumFinInt_int_mul_left]
  apply congrArg (sumFinInt 12)
  funext j
  exact Int.mul_assoc _ _ _

/-- PROVED: the normalized typed projector is idempotent as an exact QFrac
value at every ring site; the stored numerator/denominator pairs may differ. -/
theorem modeProjector_idempotent_value (k : ModeBlock)
    (x : FractionScaledModeState) (i : Fin 12) :
    sameModeCoefficientValue
      ((modeProjector k (modeProjector k x)).at i)
      ((modeProjector k x).at i) := by
  have hn := congrFun (scaledMode_idempotent k x.numerator) i
  change (scaledModeProjector k (scaledModeProjector k x.numerator) i) *
      Int.ofNat (12 * x.denominator.val) =
    (scaledModeProjector k x.numerator i) *
      Int.ofNat (12 * (12 * x.denominator.val))
  rw [hn]
  have hnat : 12 * (12 * x.denominator.val) =
      (12 * x.denominator.val) * 12 := by omega
  have hden : Int.ofNat (12 * (12 * x.denominator.val)) =
      Int.ofNat (12 * x.denominator.val) * 12 := by
    calc
      Int.ofNat (12 * (12 * x.denominator.val)) =
          Int.ofNat ((12 * x.denominator.val) * 12) := congrArg Int.ofNat hnat
      _ = Int.ofNat (12 * x.denominator.val) * 12 := by
        calc
          Int.ofNat ((12 * x.denominator.val) * 12) =
              Int.ofNat (12 * x.denominator.val) * Int.ofNat 12 :=
            Int.ofNat_mul _ _
          _ = Int.ofNat (12 * x.denominator.val) * 12 := by rfl
  calc
    (12 * scaledModeProjector k x.numerator i) *
        Int.ofNat (12 * x.denominator.val) =
      (Int.ofNat (12 * x.denominator.val) * 12) *
        scaledModeProjector k x.numerator i := by ac_rfl
    _ = Int.ofNat (12 * (12 * x.denominator.val)) *
        scaledModeProjector k x.numerator i := by rw [← hden]
    _ = scaledModeProjector k x.numerator i *
        Int.ofNat (12 * (12 * x.denominator.val)) := by ac_rfl

/-- PROVED: distinct scaled block projectors compose to zero. -/
theorem scaledMode_orthogonal {k l : ModeBlock} (h : k ≠ l)
    (x : Block2_1.CycleState) :
    scaledModeProjector k (scaledModeProjector l x) = fun _ => 0 := by
  change applyModeMatrix (modeMatrixEntry k) (applyModeMatrix (modeMatrixEntry l) x) = _
  rw [applyModeMatrix_product]
  have hmatrix : modeMatrixProduct (modeMatrixEntry k) (modeMatrixEntry l) =
      fun _ _ => 0 := by
    funext i j
    exact modeMatrix_orthogonal h i j
  rw [hmatrix]
  funext _
  simp [applyModeMatrix, sumFinInt_zero]

/-- PROVED: every scaled block projector commutes with the cyclic shift. -/
theorem scaledMode_commutes_shift (k : ModeBlock) (x : Block2_1.CycleState) :
    scaledModeProjector k (Block2_1.cycleShift x) =
      Block2_1.cycleShift (scaledModeProjector k x) := by
  calc
    scaledModeProjector k (Block2_1.cycleShift x) =
        applyModeMatrix (modeMatrixEntry k) (applyModeMatrix cycleShiftMatrix x) :=
      congrArg (applyModeMatrix (modeMatrixEntry k)) (cycleShiftMatrix_apply x).symm
    _ = applyModeMatrix cycleShiftMatrix (applyModeMatrix (modeMatrixEntry k) x) := by
      rw [applyModeMatrix_product, applyModeMatrix_product]
      exact applyModeMatrix_congr (modeMatrix_commutes_shift k) x
    _ = Block2_1.cycleShift (scaledModeProjector k x) :=
      cycleShiftMatrix_apply (scaledModeProjector k x)

/-- PROVED: every scaled block projector commutes with the cycle Laplacian. -/
theorem scaledMode_commutes_laplacian (k : ModeBlock) (x : Block2_1.CycleState) :
    scaledModeProjector k (Block2_1.cycleLaplacian x) =
      Block2_1.cycleLaplacian (scaledModeProjector k x) := by
  calc
    scaledModeProjector k (Block2_1.cycleLaplacian x) =
        applyModeMatrix (modeMatrixEntry k) (applyModeMatrix cycleLaplacianMatrix x) :=
      congrArg (applyModeMatrix (modeMatrixEntry k)) (cycleLaplacianMatrix_apply x).symm
    _ = applyModeMatrix cycleLaplacianMatrix (applyModeMatrix (modeMatrixEntry k) x) := by
      rw [applyModeMatrix_product, applyModeMatrix_product]
      exact applyModeMatrix_congr (modeMatrix_commutes_laplacian k) x
    _ = Block2_1.cycleLaplacian (scaledModeProjector k x) :=
      cycleLaplacianMatrix_apply (scaledModeProjector k x)

/-- SPECIFIED: product carriers carry independent 12-ring states pointwise. -/
abbrev ProductCycleState (α : Type) := α → Block2_1.CycleState

/-- SPECIFIED: lift each scaled block projector pointwise to any product carrier. -/
def scaledProductModeProjector {α : Type} (k : ModeBlock)
    (x : ProductCycleState α) : ProductCycleState α :=
  fun a => scaledModeProjector k (x a)

/-- PROVED: product-carrier reconstruction retains the exact scale 12. -/
theorem scaledProductMode_reconstruction {α : Type} (x : ProductCycleState α) :
    (fun a => scaledModeSum (x a)) = fun a i => (12 : Int) * x a i := by
  funext a
  exact scaledMode_reconstruction (x a)

/-- PROVED: product-carrier projector idempotence is inherited pointwise. -/
theorem scaledProductMode_idempotent {α : Type} (k : ModeBlock)
    (x : ProductCycleState α) :
    scaledProductModeProjector k (scaledProductModeProjector k x) =
      fun a i => (12 : Int) * scaledProductModeProjector k x a i := by
  funext a
  exact scaledMode_idempotent k (x a)

/-- PROVED: product-carrier projectors commute pointwise with the cycle shift. -/
theorem scaledProductMode_commutes_shift {α : Type} (k : ModeBlock)
    (x : ProductCycleState α) :
    (fun a => scaledModeProjector k (Block2_1.cycleShift (x a))) =
      (fun a => Block2_1.cycleShift (scaledModeProjector k (x a))) := by
  funext a
  exact scaledMode_commutes_shift k (x a)

/-- PROVED: product-carrier projectors commute pointwise with the Laplacian. -/
theorem scaledProductMode_commutes_laplacian {α : Type} (k : ModeBlock)
    (x : ProductCycleState α) :
    (fun a => scaledModeProjector k (Block2_1.cycleLaplacian (x a))) =
      (fun a => Block2_1.cycleLaplacian (scaledModeProjector k (x a))) := by
  funext a
  exact scaledMode_commutes_laplacian k (x a)

end Block3_1
