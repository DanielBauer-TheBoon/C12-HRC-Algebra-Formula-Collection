import block_2_2.PlaquetteInterface

namespace Block2_3

/-- SPECIFIED: vertices of the finite cubical carrier. -/
abbrev CubeVertex (m n p : Nat) := Fin (m + 1) × Fin (n + 1) × Fin (p + 1)

/-- SPECIFIED: oriented edges parallel to the first coordinate. -/
abbrev XEdge (m n p : Nat) := Fin m × Fin (n + 1) × Fin (p + 1)
/-- SPECIFIED: oriented edges parallel to the second coordinate. -/
abbrev YEdge (m n p : Nat) := Fin (m + 1) × Fin n × Fin (p + 1)
/-- SPECIFIED: oriented edges parallel to the third coordinate. -/
abbrev ZEdge (m n p : Nat) := Fin (m + 1) × Fin (n + 1) × Fin p
abbrev CubeEdge (m n p : Nat) := XEdge m n p ⊕ YEdge m n p ⊕ ZEdge m n p

/-- SPECIFIED: square faces normal to the first coordinate. -/
abbrev XFace (m n p : Nat) := Fin (m + 1) × Fin n × Fin p
/-- SPECIFIED: square faces normal to the second coordinate. -/
abbrev YFace (m n p : Nat) := Fin m × Fin (n + 1) × Fin p
/-- SPECIFIED: square faces normal to the third coordinate. -/
abbrev ZFace (m n p : Nat) := Fin m × Fin n × Fin (p + 1)
abbrev CubeFace (m n p : Nat) := XFace m n p ⊕ YFace m n p ⊕ ZFace m n p

/-- SPECIFIED: elementary cubic volume cells. -/
abbrev CubeCell (m n p : Nat) := Fin m × Fin n × Fin p

abbrev VertexChain3 (m n p : Nat) := CubeVertex m n p → Int
abbrev EdgeChain3 (m n p : Nat) := CubeEdge m n p → Int
abbrev SurfaceChain3 (m n p : Nat) := CubeFace m n p → Int
/-- SPECIFIED: integer-valued chains on elementary cubic cells. -/
abbrev VolumeChain3 (m n p : Nat) := CubeCell m n p → Int

/-- SPECIFIED: periodic operator vertices; this wrapped operator model is separate from the open cubical boundaries below. -/
abbrev PeriodicVertex3 (m n p : Nat) := Fin (m + 1) × Fin (n + 1) × Fin (p + 1)
/-- SPECIFIED: integer-valued states on the periodic 3D vertex carrier. -/
abbrev PeriodicChain3 (m n p : Nat) := PeriodicVertex3 m n p → Int

/-- SPECIFIED: forward cyclic pullback shift in the first coordinate. -/
def shiftX3 {m n p : Nat} (f : PeriodicChain3 m n p) : PeriodicChain3 m n p := fun v =>
  f (finSuccMod m v.1, v.2.1, v.2.2)
/-- SPECIFIED: inverse cyclic pullback shift in the first coordinate. -/
def shiftX3Inv {m n p : Nat} (f : PeriodicChain3 m n p) : PeriodicChain3 m n p := fun v =>
  f (finPredMod m v.1, v.2.1, v.2.2)
/-- SPECIFIED: forward cyclic pullback shift in the second coordinate. -/
def shiftY3 {m n p : Nat} (f : PeriodicChain3 m n p) : PeriodicChain3 m n p := fun v =>
  f (v.1, finSuccMod n v.2.1, v.2.2)
/-- SPECIFIED: inverse cyclic pullback shift in the second coordinate. -/
def shiftY3Inv {m n p : Nat} (f : PeriodicChain3 m n p) : PeriodicChain3 m n p := fun v =>
  f (v.1, finPredMod n v.2.1, v.2.2)
/-- SPECIFIED: forward cyclic pullback shift in the third coordinate. -/
def shiftZ3 {m n p : Nat} (f : PeriodicChain3 m n p) : PeriodicChain3 m n p := fun v =>
  f (v.1, v.2.1, finSuccMod p v.2.2)
/-- SPECIFIED: inverse cyclic pullback shift in the third coordinate. -/
def shiftZ3Inv {m n p : Nat} (f : PeriodicChain3 m n p) : PeriodicChain3 m n p := fun v =>
  f (v.1, v.2.1, finPredMod p v.2.2)

/-- SPECIFIED: positive-sign x-axis component `2I - Sx - Sx⁻¹`. -/
def laplacianX3 {m n p : Nat} (f : PeriodicChain3 m n p) : PeriodicChain3 m n p := fun v =>
  f v + f v - shiftX3 f v - shiftX3Inv f v
/-- SPECIFIED: positive-sign y-axis component `2I - Sy - Sy⁻¹`. -/
def laplacianY3 {m n p : Nat} (f : PeriodicChain3 m n p) : PeriodicChain3 m n p := fun v =>
  f v + f v - shiftY3 f v - shiftY3Inv f v
/-- SPECIFIED: positive-sign z-axis component `2I - Sz - Sz⁻¹`. -/
def laplacianZ3 {m n p : Nat} (f : PeriodicChain3 m n p) : PeriodicChain3 m n p := fun v =>
  f v + f v - shiftZ3 f v - shiftZ3Inv f v
/-- SPECIFIED: positive semidefinite seven-point Laplacian on the periodic carrier. -/
def laplacian3D {m n p : Nat} (f : PeriodicChain3 m n p) : PeriodicChain3 m n p := fun v =>
  laplacianX3 f v + laplacianY3 f v + laplacianZ3 f v

/-- SPECIFIED: finite integer pairing, summed over all periodic vertices. -/
def innerProduct3 {m n p : Nat} (f g : PeriodicChain3 m n p) : Int :=
  sumFinInt (p + 1) (fun k => sumFinInt (n + 1) (fun j =>
    sumFinInt (m + 1) (fun i => f (i, j, k) * g (i, j, k))))

/-- SPECIFIED: x-axis Dirichlet sum on the periodic carrier. -/
def energyX3 {m n p : Nat} (f : PeriodicChain3 m n p) : Int :=
  innerProduct3 (fun v => shiftX3 f v - f v) (fun v => shiftX3 f v - f v)
/-- SPECIFIED: y-axis Dirichlet sum on the periodic carrier. -/
def energyY3 {m n p : Nat} (f : PeriodicChain3 m n p) : Int :=
  innerProduct3 (fun v => shiftY3 f v - f v) (fun v => shiftY3 f v - f v)
/-- SPECIFIED: z-axis Dirichlet sum on the periodic carrier. -/
def energyZ3 {m n p : Nat} (f : PeriodicChain3 m n p) : Int :=
  innerProduct3 (fun v => shiftZ3 f v - f v) (fun v => shiftZ3 f v - f v)

inductive ShiftDirection3 where
  | x | xInv | y | yInv | z | zInv
  deriving DecidableEq

/-- SPECIFIED: select one of the six coordinate pullback shifts. -/
def shift3 {m n p : Nat} (d : ShiftDirection3) (f : PeriodicChain3 m n p) : PeriodicChain3 m n p :=
  match d with
  | .x => shiftX3 f | .xInv => shiftX3Inv f
  | .y => shiftY3 f | .yInv => shiftY3Inv f
  | .z => shiftZ3 f | .zInv => shiftZ3Inv f

/-- SPECIFIED: select the inverse direction for a coordinate shift. -/
def inverseDirection3 : ShiftDirection3 → ShiftDirection3
  | .x => .xInv | .xInv => .x | .y => .yInv | .yInv => .y | .z => .zInv | .zInv => .z

/-- PROVED: each of the three coordinate shifts has the stated inverse on the left. -/
theorem shift3_inverse_left {m n p : Nat} (d : ShiftDirection3) (f : PeriodicChain3 m n p) :
    shift3 (inverseDirection3 d) (shift3 d f) = f := by
  cases d <;> funext v <;> rcases v with ⟨i, j, k⟩ <;>
    simp [shift3, inverseDirection3, shiftX3, shiftX3Inv, shiftY3, shiftY3Inv,
      shiftZ3, shiftZ3Inv, finSuccMod_finPredMod, finPredMod_finSuccMod]

/-- PROVED: each of the three coordinate shifts has the stated inverse on the right. -/
theorem shift3_inverse_right {m n p : Nat} (d : ShiftDirection3) (f : PeriodicChain3 m n p) :
    shift3 d (shift3 (inverseDirection3 d) f) = f := by
  cases d <;> funext v <;> rcases v with ⟨i, j, k⟩ <;>
    simp [shift3, inverseDirection3, shiftX3, shiftX3Inv, shiftY3, shiftY3Inv,
      shiftZ3, shiftZ3Inv, finSuccMod_finPredMod, finPredMod_finSuccMod]

/-- PROVED: the x inverse shift after the x shift returns the original state. -/
theorem shiftX3Inv_shiftX3 {m n p : Nat} (f : PeriodicChain3 m n p) :
    shiftX3Inv (shiftX3 f) = f := shift3_inverse_left .x f
/-- PROVED: the x shift after the x inverse shift returns the original state. -/
theorem shiftX3_shiftX3Inv {m n p : Nat} (f : PeriodicChain3 m n p) :
    shiftX3 (shiftX3Inv f) = f := shift3_inverse_right .x f
/-- PROVED: the y inverse shift after the y shift returns the original state. -/
theorem shiftY3Inv_shiftY3 {m n p : Nat} (f : PeriodicChain3 m n p) :
    shiftY3Inv (shiftY3 f) = f := shift3_inverse_left .y f
/-- PROVED: the y shift after the y inverse shift returns the original state. -/
theorem shiftY3_shiftY3Inv {m n p : Nat} (f : PeriodicChain3 m n p) :
    shiftY3 (shiftY3Inv f) = f := shift3_inverse_right .y f
/-- PROVED: the z inverse shift after the z shift returns the original state. -/
theorem shiftZ3Inv_shiftZ3 {m n p : Nat} (f : PeriodicChain3 m n p) :
    shiftZ3Inv (shiftZ3 f) = f := shift3_inverse_left .z f
/-- PROVED: the z shift after the z inverse shift returns the original state. -/
theorem shiftZ3_shiftZ3Inv {m n p : Nat} (f : PeriodicChain3 m n p) :
    shiftZ3 (shiftZ3Inv f) = f := shift3_inverse_right .z f

/-- PROVED: every coordinate shift is bijective, witnessed by its inverse direction. -/
theorem shift3_bijective {m n p : Nat} (d : ShiftDirection3) :
    IsBijective (@shift3 m n p d) := by
  exact isBijective_of_twoSidedInverse
    (f := @shift3 m n p d) (g := @shift3 m n p (inverseDirection3 d))
    (shift3_inverse_left d) (shift3_inverse_right d)

/-- PROVED: the forward x shift is bijective. -/
theorem shiftX3_bijective {m n p : Nat} : IsBijective (@shiftX3 m n p) := shift3_bijective .x
/-- PROVED: the forward y shift is bijective. -/
theorem shiftY3_bijective {m n p : Nat} : IsBijective (@shiftY3 m n p) := shift3_bijective .y
/-- PROVED: the forward z shift is bijective. -/
theorem shiftZ3_bijective {m n p : Nat} : IsBijective (@shiftZ3 m n p) := shift3_bijective .z

/-- PROVED: all six forward/inverse cyclic pullback shifts commute pairwise. -/
theorem shift3_pairwise_commute {m n p : Nat} (d e : ShiftDirection3)
    (f : PeriodicChain3 m n p) : shift3 d (shift3 e f) = shift3 e (shift3 d f) := by
  cases d <;> cases e <;> funext v <;> rcases v with ⟨i, j, k⟩ <;>
    simp [shift3, shiftX3, shiftX3Inv, shiftY3, shiftY3Inv, shiftZ3, shiftZ3Inv,
      finSuccMod_finPredMod, finPredMod_finSuccMod]

/-- PROVED: the seven-point Laplacian commutes with every forward/inverse coordinate shift. -/
theorem laplacian3D_commute_shift {m n p : Nat} (d : ShiftDirection3)
    (f : PeriodicChain3 m n p) : laplacian3D (shift3 d f) = shift3 d (laplacian3D f) := by
  funext v
  rcases v with ⟨i, j, k⟩
  cases d <;> simp [laplacian3D, laplacianX3, laplacianY3, laplacianZ3,
    shift3, shiftX3, shiftX3Inv, shiftY3, shiftY3Inv, shiftZ3, shiftZ3Inv,
    finSuccMod_finPredMod, finPredMod_finSuccMod] <;> omega

/-- PROVED: the three coordinate components combine to the requested six-neighbor stencil. -/
theorem laplacian3D_formula {m n p : Nat} (f : PeriodicChain3 m n p) (v : PeriodicVertex3 m n p) :
    laplacian3D f v = 6 * f v -
      (shiftX3 f v + shiftX3Inv f v + shiftY3 f v + shiftY3Inv f v + shiftZ3 f v + shiftZ3Inv f v) := by
  simp [laplacian3D, laplacianX3, laplacianY3, laplacianZ3]
  omega

/-- PROVED: the periodic 3D integer pairing is symmetric. -/
theorem innerProduct3_comm {m n p : Nat} (f g : PeriodicChain3 m n p) :
    innerProduct3 f g = innerProduct3 g f := by
  simp [innerProduct3, Int.mul_comm]

/-- PROVED: the pairing distributes over addition in its second argument. -/
theorem innerProduct3_add_right {m n p : Nat} (f g h : PeriodicChain3 m n p) :
    innerProduct3 f (fun v => g v + h v) = innerProduct3 f g + innerProduct3 f h := by
  simp [innerProduct3, Int.mul_add, sumFinInt_add]

/-- PROVED: the pairing distributes over addition in its first argument. -/
theorem innerProduct3_add_left {m n p : Nat} (f g h : PeriodicChain3 m n p) :
    innerProduct3 (fun v => f v + g v) h = innerProduct3 f h + innerProduct3 g h := by
  simp [innerProduct3, Int.add_mul, sumFinInt_add]

/-- PROVED: subtraction in the second argument subtracts pairings. -/
theorem innerProduct3_sub_right {m n p : Nat} (f g h : PeriodicChain3 m n p) :
    innerProduct3 f (fun v => g v - h v) = innerProduct3 f g - innerProduct3 f h := by
  simp [innerProduct3, Int.mul_sub, sumFinInt_sub]

/-- PROVED: subtraction in the first argument subtracts pairings. -/
theorem innerProduct3_sub_left {m n p : Nat} (f g h : PeriodicChain3 m n p) :
    innerProduct3 (fun v => f v - g v) h = innerProduct3 f h - innerProduct3 g h := by
  simp [innerProduct3, Int.sub_mul, sumFinInt_sub]

/-- PROVED: reindexing the first coordinate transfers a forward shift to the inverse on the other factor. -/
theorem innerProduct3_shiftX {m n p : Nat} (f g : PeriodicChain3 m n p) :
    innerProduct3 (shiftX3 f) g = innerProduct3 f (shiftX3Inv g) := by
  unfold innerProduct3 shiftX3 shiftX3Inv
  apply congrArg (sumFinInt (p + 1))
  funext k
  apply congrArg (sumFinInt (n + 1))
  funext j
  have h := sumFinInt_finSuccMod_shift m
    (fun i => f (i, j, k) * g (finPredMod m i, j, k))
  simpa [finPredMod_finSuccMod] using h

/-- PROVED: reindexing the second coordinate transfers a forward shift to its inverse. -/
theorem innerProduct3_shiftY {m n p : Nat} (f g : PeriodicChain3 m n p) :
    innerProduct3 (shiftY3 f) g = innerProduct3 f (shiftY3Inv g) := by
  unfold innerProduct3 shiftY3 shiftY3Inv
  apply congrArg (sumFinInt (p + 1))
  funext k
  have h := sumFinInt_finSuccMod_shift n
    (fun j => sumFinInt (m + 1) (fun i =>
      f (i, j, k) * g (i, finPredMod n j, k)))
  simpa [finPredMod_finSuccMod] using h

/-- PROVED: reindexing the third coordinate transfers a forward shift to its inverse. -/
theorem innerProduct3_shiftZ {m n p : Nat} (f g : PeriodicChain3 m n p) :
    innerProduct3 (shiftZ3 f) g = innerProduct3 f (shiftZ3Inv g) := by
  unfold innerProduct3 shiftZ3 shiftZ3Inv
  have h := sumFinInt_finSuccMod_shift p
    (fun k => sumFinInt (n + 1) (fun j => sumFinInt (m + 1) (fun i =>
      f (i, j, k) * g (i, j, finPredMod p k))))
  simpa [finPredMod_finSuccMod] using h

/-- PROVED: the shift-transfer identity holds for all six directed shifts. -/
theorem innerProduct3_shift_transfer {m n p : Nat} (d : ShiftDirection3)
    (f g : PeriodicChain3 m n p) :
    innerProduct3 (shift3 d f) g = innerProduct3 f (shift3 (inverseDirection3 d) g) := by
  cases d with
  | x => exact innerProduct3_shiftX f g
  | xInv =>
      simp only [shift3, inverseDirection3]
      unfold innerProduct3 shiftX3 shiftX3Inv
      apply congrArg (sumFinInt (p + 1))
      funext k
      apply congrArg (sumFinInt (n + 1))
      funext j
      have h := sumFinInt_finPredMod_shift m
        (fun i => f (i, j, k) * g (finSuccMod m i, j, k))
      simpa [finSuccMod_finPredMod] using h
  | y => exact innerProduct3_shiftY f g
  | yInv =>
      simp only [shift3, inverseDirection3]
      unfold innerProduct3 shiftY3 shiftY3Inv
      apply congrArg (sumFinInt (p + 1))
      funext k
      have h := sumFinInt_finPredMod_shift n (fun j => sumFinInt (m + 1) (fun i =>
        f (i, j, k) * g (i, finSuccMod n j, k)))
      simpa [finSuccMod_finPredMod] using h
  | z => exact innerProduct3_shiftZ f g
  | zInv =>
      simp only [shift3, inverseDirection3]
      unfold innerProduct3 shiftZ3 shiftZ3Inv
      have h := sumFinInt_finPredMod_shift p (fun k => sumFinInt (n + 1) (fun j =>
        sumFinInt (m + 1) (fun i => f (i, j, k) * g (i, j, finSuccMod p k))))
      simpa [finSuccMod_finPredMod] using h

private theorem int_square_nonneg3 (z : Int) : 0 ≤ z * z := by
  by_cases hz : 0 ≤ z
  · exact Int.mul_nonneg hz hz
  · have hn : 0 ≤ -z := by omega
    have hs := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at hs
    exact hs

/-- PROVED: the x-axis Dirichlet sum is nonnegative. -/
theorem energyX3_nonneg {m n p : Nat} (f : PeriodicChain3 m n p) : 0 ≤ energyX3 f := by
  unfold energyX3 innerProduct3
  apply sumFinInt_nonneg
  intro k
  apply sumFinInt_nonneg
  intro j
  apply sumFinInt_nonneg
  intro i
  exact int_square_nonneg3 _

/-- PROVED: the y-axis Dirichlet sum is nonnegative. -/
theorem energyY3_nonneg {m n p : Nat} (f : PeriodicChain3 m n p) : 0 ≤ energyY3 f := by
  unfold energyY3 innerProduct3
  apply sumFinInt_nonneg
  intro k
  apply sumFinInt_nonneg
  intro j
  apply sumFinInt_nonneg
  intro i
  exact int_square_nonneg3 _

/-- PROVED: the z-axis Dirichlet sum is nonnegative. -/
theorem energyZ3_nonneg {m n p : Nat} (f : PeriodicChain3 m n p) : 0 ≤ energyZ3 f := by
  unfold energyZ3 innerProduct3
  apply sumFinInt_nonneg
  intro k
  apply sumFinInt_nonneg
  intro j
  apply sumFinInt_nonneg
  intro i
  exact int_square_nonneg3 _

/-- PROVED: x-axis pairing is the positive x-axis Dirichlet energy. -/
theorem innerProduct3_lapX_energy {m n p : Nat} (f : PeriodicChain3 m n p) :
    innerProduct3 f (laplacianX3 f) = energyX3 f := by
  let a := innerProduct3 f (shiftX3 f)
  let b := innerProduct3 f (shiftX3Inv f)
  let q := innerProduct3 f f
  have hab : a = b := by
    dsimp [a, b]
    calc
      innerProduct3 f (shiftX3 f) = innerProduct3 (shiftX3Inv f) f :=
        (innerProduct3_shift_transfer .xInv f f).symm
      _ = innerProduct3 f (shiftX3Inv f) := innerProduct3_comm _ _
  have hnorm : innerProduct3 (shiftX3 f) (shiftX3 f) = q := by
    dsimp [q]
    calc
      innerProduct3 (shiftX3 f) (shiftX3 f) = innerProduct3 f (shiftX3Inv (shiftX3 f)) :=
        innerProduct3_shiftX f (shiftX3 f)
      _ = innerProduct3 f f := by rw [shiftX3Inv_shiftX3]
  have hcross : innerProduct3 (shiftX3 f) f = b := by
    dsimp [b]
    exact innerProduct3_shiftX f f
  have ha : innerProduct3 f (shiftX3 f) = a := rfl
  have henergy : energyX3 f = q - b - a + q := by
    dsimp [energyX3]
    rw [innerProduct3_sub_left, innerProduct3_sub_right, innerProduct3_sub_right]
    rw [hnorm, hcross, ha]
    omega
  calc
    innerProduct3 f (laplacianX3 f) = q + q - a - b := by
      unfold laplacianX3
      simp only [innerProduct3_add_right, innerProduct3_sub_right]
    _ = energyX3 f := by rw [hab, henergy]; omega

/-- PROVED: y-axis pairing is the positive y-axis Dirichlet energy. -/
theorem innerProduct3_lapY_energy {m n p : Nat} (f : PeriodicChain3 m n p) :
    innerProduct3 f (laplacianY3 f) = energyY3 f := by
  let a := innerProduct3 f (shiftY3 f)
  let b := innerProduct3 f (shiftY3Inv f)
  let q := innerProduct3 f f
  have hab : a = b := by
    dsimp [a, b]
    calc
      innerProduct3 f (shiftY3 f) = innerProduct3 (shiftY3Inv f) f :=
        (innerProduct3_shift_transfer .yInv f f).symm
      _ = innerProduct3 f (shiftY3Inv f) := innerProduct3_comm _ _
  have hnorm : innerProduct3 (shiftY3 f) (shiftY3 f) = q := by
    dsimp [q]
    calc
      innerProduct3 (shiftY3 f) (shiftY3 f) = innerProduct3 f (shiftY3Inv (shiftY3 f)) :=
        innerProduct3_shiftY f (shiftY3 f)
      _ = innerProduct3 f f := by rw [shiftY3Inv_shiftY3]
  have hcross : innerProduct3 (shiftY3 f) f = b := by
    dsimp [b]
    exact innerProduct3_shiftY f f
  have ha : innerProduct3 f (shiftY3 f) = a := rfl
  have henergy : energyY3 f = q - b - a + q := by
    dsimp [energyY3]
    rw [innerProduct3_sub_left, innerProduct3_sub_right, innerProduct3_sub_right]
    rw [hnorm, hcross, ha]
    omega
  calc
    innerProduct3 f (laplacianY3 f) = q + q - a - b := by
      unfold laplacianY3
      simp only [innerProduct3_add_right, innerProduct3_sub_right]
    _ = energyY3 f := by rw [hab, henergy]; omega

/-- PROVED: z-axis pairing is the positive z-axis Dirichlet energy. -/
theorem innerProduct3_lapZ_energy {m n p : Nat} (f : PeriodicChain3 m n p) :
    innerProduct3 f (laplacianZ3 f) = energyZ3 f := by
  let a := innerProduct3 f (shiftZ3 f)
  let b := innerProduct3 f (shiftZ3Inv f)
  let q := innerProduct3 f f
  have hab : a = b := by
    dsimp [a, b]
    calc
      innerProduct3 f (shiftZ3 f) = innerProduct3 (shiftZ3Inv f) f :=
        (innerProduct3_shift_transfer .zInv f f).symm
      _ = innerProduct3 f (shiftZ3Inv f) := innerProduct3_comm _ _
  have hnorm : innerProduct3 (shiftZ3 f) (shiftZ3 f) = q := by
    dsimp [q]
    calc
      innerProduct3 (shiftZ3 f) (shiftZ3 f) = innerProduct3 f (shiftZ3Inv (shiftZ3 f)) :=
        innerProduct3_shiftZ f (shiftZ3 f)
      _ = innerProduct3 f f := by rw [shiftZ3Inv_shiftZ3]
  have hcross : innerProduct3 (shiftZ3 f) f = b := by
    dsimp [b]
    exact innerProduct3_shiftZ f f
  have ha : innerProduct3 f (shiftZ3 f) = a := rfl
  have henergy : energyZ3 f = q - b - a + q := by
    dsimp [energyZ3]
    rw [innerProduct3_sub_left, innerProduct3_sub_right, innerProduct3_sub_right]
    rw [hnorm, hcross, ha]
    omega
  calc
    innerProduct3 f (laplacianZ3 f) = q + q - a - b := by
      unfold laplacianZ3
      simp only [innerProduct3_add_right, innerProduct3_sub_right]
    _ = energyZ3 f := by rw [hab, henergy]; omega

/-- PROVED: each positive-sign coordinate Laplacian is self-adjoint. -/
theorem innerProduct3_lapX_symmetric {m n p : Nat} (f g : PeriodicChain3 m n p) :
    innerProduct3 f (laplacianX3 g) = innerProduct3 (laplacianX3 f) g := by
  unfold laplacianX3
  simp only [innerProduct3_add_right, innerProduct3_sub_right,
    innerProduct3_add_left, innerProduct3_sub_left]
  have h₁ : innerProduct3 f (shiftX3 g) = innerProduct3 (shiftX3Inv f) g := by
    simpa [shift3, inverseDirection3, shiftX3, shiftX3Inv] using
      (innerProduct3_shift_transfer .xInv f g).symm
  have h₂ : innerProduct3 f (shiftX3Inv g) = innerProduct3 (shiftX3 f) g := by
    simpa [shift3, inverseDirection3, shiftX3, shiftX3Inv] using
      (innerProduct3_shift_transfer .x f g).symm
  rw [h₂, h₁]
  omega

/-- PROVED: each positive-sign coordinate Laplacian is self-adjoint. -/
theorem innerProduct3_lapY_symmetric {m n p : Nat} (f g : PeriodicChain3 m n p) :
    innerProduct3 f (laplacianY3 g) = innerProduct3 (laplacianY3 f) g := by
  unfold laplacianY3
  simp only [innerProduct3_add_right, innerProduct3_sub_right,
    innerProduct3_add_left, innerProduct3_sub_left]
  have h₁ : innerProduct3 f (shiftY3 g) = innerProduct3 (shiftY3Inv f) g := by
    simpa [shift3, inverseDirection3, shiftY3, shiftY3Inv] using
      (innerProduct3_shift_transfer .yInv f g).symm
  have h₂ : innerProduct3 f (shiftY3Inv g) = innerProduct3 (shiftY3 f) g := by
    simpa [shift3, inverseDirection3, shiftY3, shiftY3Inv] using
      (innerProduct3_shift_transfer .y f g).symm
  rw [h₂, h₁]
  omega

/-- PROVED: each positive-sign coordinate Laplacian is self-adjoint. -/
theorem innerProduct3_lapZ_symmetric {m n p : Nat} (f g : PeriodicChain3 m n p) :
    innerProduct3 f (laplacianZ3 g) = innerProduct3 (laplacianZ3 f) g := by
  unfold laplacianZ3
  simp only [innerProduct3_add_right, innerProduct3_sub_right,
    innerProduct3_add_left, innerProduct3_sub_left]
  have h₁ : innerProduct3 f (shiftZ3 g) = innerProduct3 (shiftZ3Inv f) g := by
    simpa [shift3, inverseDirection3, shiftZ3, shiftZ3Inv] using
      (innerProduct3_shift_transfer .zInv f g).symm
  have h₂ : innerProduct3 f (shiftZ3Inv g) = innerProduct3 (shiftZ3 f) g := by
    simpa [shift3, inverseDirection3, shiftZ3, shiftZ3Inv] using
      (innerProduct3_shift_transfer .z f g).symm
  rw [h₂, h₁]
  omega

/-- PROVED: the full seven-point Laplacian is self-adjoint for the finite integer pairing. -/
theorem laplacian3D_symmetric {m n p : Nat} (f g : PeriodicChain3 m n p) :
    innerProduct3 f (laplacian3D g) = innerProduct3 (laplacian3D f) g := by
  unfold laplacian3D
  simp only [innerProduct3_add_right, innerProduct3_add_left]
  rw [innerProduct3_lapX_symmetric, innerProduct3_lapY_symmetric,
    innerProduct3_lapZ_symmetric]

/-- PROVED: the quadratic pairing equals the sum of the three coordinate Dirichlet energies. -/
theorem innerProduct3_laplacian_energy {m n p : Nat} (f : PeriodicChain3 m n p) :
    innerProduct3 f (laplacian3D f) = energyX3 f + energyY3 f + energyZ3 f := by
  unfold laplacian3D
  simp only [innerProduct3_add_right]
  rw [innerProduct3_lapX_energy, innerProduct3_lapY_energy, innerProduct3_lapZ_energy]

/-- PROVED: the quadratic pairing of the positive seven-point Laplacian is nonnegative. -/
theorem laplacian3D_quadratic_nonneg {m n p : Nat} (f : PeriodicChain3 m n p) :
    0 ≤ innerProduct3 f (laplacian3D f) := by
  rw [innerProduct3_laplacian_energy]
  have hx := energyX3_nonneg f
  have hy := energyY3_nonneg f
  have hz := energyZ3_nonneg f
  omega

/-- PROVED: the periodic 3D Laplacian annihilates all constant chains. -/
theorem laplacian3D_constant_zero {m n p : Nat} (c : Int) :
    @laplacian3D m n p (fun _ : PeriodicVertex3 m n p => c) = fun _ => 0 := by
  funext _
  simp [laplacian3D, laplacianX3, laplacianY3, laplacianZ3,
    shiftX3, shiftX3Inv, shiftY3, shiftY3Inv, shiftZ3, shiftZ3Inv]

/-- PROVED: zero total squares imply each term in a finite nested 3D sum is zero. -/
private theorem sum3Squares_zero_each {m n p : Nat} (a : Fin (m + 1) → Fin (n + 1) → Fin (p + 1) → Int)
    (h : sumFinInt (p + 1) (fun k => sumFinInt (n + 1) (fun j =>
      sumFinInt (m + 1) (fun i => a i j k * a i j k))) = 0) :
    ∀ i j k, a i j k * a i j k = 0 := by
  have hk : ∀ k, sumFinInt (n + 1) (fun j => sumFinInt (m + 1) (fun i =>
      a i j k * a i j k)) = 0 := by
    apply sumFinInt_nonneg_eq_zero (p + 1)
    · intro k
      apply sumFinInt_nonneg
      intro j
      apply sumFinInt_nonneg
      intro i
      exact int_square_nonneg3 (a i j k)
    · exact h
  have hj : ∀ k j, sumFinInt (m + 1) (fun i => a i j k * a i j k) = 0 := by
    intro k j
    have hzeros := sumFinInt_nonneg_eq_zero (n + 1)
      (fun j => sumFinInt (m + 1) (fun i => a i j k * a i j k))
      (by intro j; apply sumFinInt_nonneg; intro i; exact int_square_nonneg3 (a i j k))
      (hk k)
    exact hzeros j
  intro i j k
  exact (sumFinInt_nonneg_eq_zero (m + 1) (fun i => a i j k * a i j k)
    (by intro i; exact int_square_nonneg3 (a i j k)) (hj k j)) i

/-- PROVED: the periodic seven-point Laplacian has exactly the constant chains in its kernel. -/
theorem laplacian3D_zero_iff_constant {m n p : Nat} (f : PeriodicChain3 m n p) :
    laplacian3D f = (fun _ => 0) ↔ ∃ c : Int, ∀ v, f v = c := by
  constructor
  · intro hL
    have hpair : innerProduct3 f (laplacian3D f) = 0 := by
      rw [hL]
      simp [innerProduct3, sumFinInt_zero]
    have henergy := innerProduct3_laplacian_energy f
    rw [hpair] at henergy
    have hEx : energyX3 f = 0 := by
      have hx := energyX3_nonneg f
      have hy := energyY3_nonneg f
      have hz := energyZ3_nonneg f
      omega
    have hEy : energyY3 f = 0 := by
      have hy := energyY3_nonneg f
      have hz := energyZ3_nonneg f
      omega
    have hEz : energyZ3 f = 0 := by omega
    have hXpt : ∀ i j k, (shiftX3 f (i, j, k) - f (i, j, k)) *
        (shiftX3 f (i, j, k) - f (i, j, k)) = 0 := by
      unfold energyX3 innerProduct3 at hEx
      exact sum3Squares_zero_each (fun i j k => shiftX3 f (i, j, k) - f (i, j, k)) hEx
    have hYpt : ∀ i j k, (shiftY3 f (i, j, k) - f (i, j, k)) *
        (shiftY3 f (i, j, k) - f (i, j, k)) = 0 := by
      unfold energyY3 innerProduct3 at hEy
      exact sum3Squares_zero_each (fun i j k => shiftY3 f (i, j, k) - f (i, j, k)) hEy
    have hZpt : ∀ i j k, (shiftZ3 f (i, j, k) - f (i, j, k)) *
        (shiftZ3 f (i, j, k) - f (i, j, k)) = 0 := by
      unfold energyZ3 innerProduct3 at hEz
      exact sum3Squares_zero_each (fun i j k => shiftZ3 f (i, j, k) - f (i, j, k)) hEz
    have hxedge : ∀ i : Fin m, ∀ j : Fin (n + 1), ∀ k : Fin (p + 1),
        f (i.succ, j, k) = f (i.castSucc, j, k) := by
      intro i j k
      have hs := hXpt i.castSucc j k
      change (shiftX3 f (i.castSucc, j, k) - f (i.castSucc, j, k)) *
        (shiftX3 f (i.castSucc, j, k) - f (i.castSucc, j, k)) = 0 at hs
      rcases Int.mul_eq_zero.mp hs with h | h
      · have heq := Int.sub_eq_zero.mp h
        dsimp [shiftX3] at heq
        rw [finSuccMod_castSucc] at heq
        exact heq
      · have heq := Int.sub_eq_zero.mp h
        dsimp [shiftX3] at heq
        rw [finSuccMod_castSucc] at heq
        exact heq
    have hyedge : ∀ i : Fin (m + 1), ∀ j : Fin n, ∀ k : Fin (p + 1),
        f (i, j.succ, k) = f (i, j.castSucc, k) := by
      intro i j k
      have hs := hYpt i j.castSucc k
      rcases Int.mul_eq_zero.mp hs with h | h
      · have heq := Int.sub_eq_zero.mp h
        dsimp [shiftY3] at heq
        rw [finSuccMod_castSucc] at heq
        exact heq
      · have heq := Int.sub_eq_zero.mp h
        dsimp [shiftY3] at heq
        rw [finSuccMod_castSucc] at heq
        exact heq
    have hzedge : ∀ i : Fin (m + 1), ∀ j : Fin (n + 1), ∀ k : Fin p,
        f (i, j, k.succ) = f (i, j, k.castSucc) := by
      intro i j k
      have hs := hZpt i j k.castSucc
      rcases Int.mul_eq_zero.mp hs with h | h
      · have heq := Int.sub_eq_zero.mp h
        dsimp [shiftZ3] at heq
        rw [finSuccMod_castSucc] at heq
        exact heq
      · have heq := Int.sub_eq_zero.mp h
        dsimp [shiftZ3] at heq
        rw [finSuccMod_castSucc] at heq
        exact heq
    have hxconst : ∀ i : Fin (m + 1), ∀ j : Fin (n + 1), ∀ k : Fin (p + 1),
        f (i, j, k) = f (0, j, k) := by
      intro i
      induction i using Fin.induction with
      | zero => intro j k; rfl
      | succ i ih => intro j k; exact (hxedge i j k).trans (ih j k)
    have hyconst : ∀ i : Fin (m + 1), ∀ j : Fin (n + 1), ∀ k : Fin (p + 1),
        f (i, j, k) = f (i, 0, k) := by
      intro i j
      induction j using Fin.induction with
      | zero => intro k; rfl
      | succ j ih => intro k; exact (hyedge i j k).trans (ih k)
    have hzconst : ∀ i : Fin (m + 1), ∀ j : Fin (n + 1), ∀ k : Fin (p + 1),
        f (i, j, k) = f (i, j, 0) := by
      intro i j k
      induction k using Fin.induction with
      | zero => rfl
      | succ k ih => exact (hzedge i j k).trans ih
    refine ⟨f (0, 0, 0), ?_⟩
    intro v
    rcases v with ⟨i, j, k⟩
    calc
      f (i, j, k) = f (0, j, k) := hxconst i j k
      _ = f (0, 0, k) := hyconst 0 j k
      _ = f (0, 0, 0) := hzconst 0 0 k
  · rintro ⟨c, hc⟩
    have hfun : f = fun _ => c := funext hc
    rw [hfun, laplacian3D_constant_zero]

/-- SPECIFIED: injectivity predicate for plain functions, independent of Mathlib. -/
def InjectiveMap {α β : Type} (f : α → β) : Prop :=
  ∀ ⦃a b⦄, f a = f b → a = b

/-- SPECIFIED: oriented boundary of one square face as its four signed edges. -/
def boundaryFace3 {m n p : Nat} (f : CubeFace m n p) : EdgeChain3 m n p := fun e =>
  match f, e with
  | Sum.inl (x, y, z), Sum.inr (Sum.inl (x', y', z')) =>
      (if x = x' ∧ y = y' ∧ z' = z.castSucc then 1 else 0) -
      (if x = x' ∧ y = y' ∧ z' = z.succ then 1 else 0)
  | Sum.inl (x, y, z), Sum.inr (Sum.inr (x', y', z')) =>
      (if x = x' ∧ y.castSucc = y' ∧ z = z' then -1 else 0) +
      (if x = x' ∧ y.succ = y' ∧ z = z' then 1 else 0)
  | Sum.inr (Sum.inl (x, y, z)), Sum.inl (x', y', z') =>
      (if x = x' ∧ y = y' ∧ z.succ = z' then 1 else 0) -
      (if x = x' ∧ y = y' ∧ z.castSucc = z' then 1 else 0)
  | Sum.inr (Sum.inl (x, y, z)), Sum.inr (Sum.inr (x', y', z')) =>
      (if x.castSucc = x' ∧ y = y' ∧ z = z' then 1 else 0) -
      (if x.succ = x' ∧ y = y' ∧ z = z' then 1 else 0)
  | Sum.inr (Sum.inr (x, y, z)), Sum.inl (x', y', z') =>
      (if x = x' ∧ y.castSucc = y' ∧ z = z' then 1 else 0) -
      (if x = x' ∧ y.succ = y' ∧ z = z' then 1 else 0)
  | Sum.inr (Sum.inr (x, y, z)), Sum.inr (Sum.inl (x', y', z')) =>
      (if x.succ = x' ∧ y = y' ∧ z = z' then 1 else 0) -
      (if x.castSucc = x' ∧ y = y' ∧ z = z' then 1 else 0)
  | _, _ => 0

private def cellBefore {n : Nat} (v : Fin (n + 1)) : Option (Fin n) :=
  if h : v.val = 0 then none else some ⟨v.val - 1, by omega⟩

private def cellAfter {n : Nat} (v : Fin (n + 1)) : Option (Fin n) :=
  if h : v.val = n then none else some ⟨v.val, by omega⟩

private def faceBefore {n : Nat} (v : Fin (n + 1)) (g : Fin n → Int) : Int :=
  (cellBefore v).elim 0 g

private def faceAfter {n : Nat} (v : Fin (n + 1)) (g : Fin n → Int) : Int :=
  (cellAfter v).elim 0 g

private def faceDifference {n : Nat} (v : Fin (n + 1)) (g : Fin n → Int) : Int :=
  faceBefore v g - faceAfter v g

private theorem faceBefore_sub {n : Nat} (v : Fin (n + 1)) (f g : Fin n → Int) :
    faceBefore v (fun i => f i - g i) = faceBefore v f - faceBefore v g := by
  cases h : cellBefore v <;> simp [faceBefore, h]

private theorem faceAfter_sub {n : Nat} (v : Fin (n + 1)) (f g : Fin n → Int) :
    faceAfter v (fun i => f i - g i) = faceAfter v f - faceAfter v g := by
  cases h : cellAfter v <;> simp [faceAfter, h]

private theorem faceBefore_before_commute {m n : Nat} (i : Fin (m + 1)) (j : Fin (n + 1))
    (f : Fin m → Fin n → Int) :
    faceBefore i (fun x => faceBefore j (fun y => f x y)) =
      faceBefore j (fun y => faceBefore i (fun x => f x y)) := by
  unfold faceBefore
  cases hi : cellBefore i <;> cases hj : cellBefore j <;> simp [hi, hj]

private theorem faceBefore_after_commute {m n : Nat} (i : Fin (m + 1)) (j : Fin (n + 1))
    (f : Fin m → Fin n → Int) :
    faceBefore i (fun x => faceAfter j (fun y => f x y)) =
      faceAfter j (fun y => faceBefore i (fun x => f x y)) := by
  unfold faceBefore faceAfter
  cases hi : cellBefore i <;> cases hj : cellAfter j <;> simp [hi, hj]

private theorem faceAfter_before_commute {m n : Nat} (i : Fin (m + 1)) (j : Fin (n + 1))
    (f : Fin m → Fin n → Int) :
    faceAfter i (fun x => faceBefore j (fun y => f x y)) =
      faceBefore j (fun y => faceAfter i (fun x => f x y)) := by
  unfold faceAfter faceBefore
  cases hi : cellAfter i <;> cases hj : cellBefore j <;> simp [hi, hj]

private theorem faceAfter_after_commute {m n : Nat} (i : Fin (m + 1)) (j : Fin (n + 1))
    (f : Fin m → Fin n → Int) :
    faceAfter i (fun x => faceAfter j (fun y => f x y)) =
      faceAfter j (fun y => faceAfter i (fun x => f x y)) := by
  unfold faceAfter
  cases hi : cellAfter i <;> cases hj : cellAfter j <;> simp [hi, hj]

private theorem faceDifference_commute {m n : Nat} (i : Fin (m + 1)) (j : Fin (n + 1))
    (f : Fin m → Fin n → Int) :
    faceDifference i (fun x => faceDifference j (fun y => f x y)) =
      faceDifference j (fun y => faceDifference i (fun x => f x y)) := by
  unfold faceDifference
  rw [faceBefore_sub, faceAfter_sub, faceBefore_sub, faceAfter_sub]
  have hbb := faceBefore_before_commute i j f
  have hba := faceBefore_after_commute i j f
  have hab := faceAfter_before_commute i j f
  have haa := faceAfter_after_commute i j f
  rw [hbb, hba, hab, haa]
  omega

/-- SPECIFIED: second cubical boundary, evaluated from the four incident oriented faces. -/
def boundary2_3d {m n p : Nat} (s : SurfaceChain3 m n p) : EdgeChain3 m n p := fun e =>
  match e with
  | Sum.inl (x, y, z) =>
      faceDifference z (fun k => s (Sum.inr (Sum.inl (x, y, k)))) -
      faceDifference y (fun j => s (Sum.inr (Sum.inr (x, j, z))))
  | Sum.inr (Sum.inl (x, y, z)) =>
      -faceDifference z (fun k => s (Sum.inl (x, y, k))) +
      faceDifference x (fun i => s (Sum.inr (Sum.inr (i, y, z))))
  | Sum.inr (Sum.inr (x, y, z)) =>
      faceDifference y (fun j => s (Sum.inl (x, j, z))) -
      faceDifference x (fun i => s (Sum.inr (Sum.inl (i, y, z))))

/-- SPECIFIED: oriented volume boundary; each fixed-coordinate face is the signed adjacent-cell difference. -/
def boundary3 {m n p : Nat} (c : VolumeChain3 m n p) : SurfaceChain3 m n p := fun face =>
  match face with
  | Sum.inl (x, y, z) =>
      faceDifference x (fun i => c (i, y, z))
  | Sum.inr (Sum.inl (x, y, z)) =>
      faceDifference y (fun j => c (x, j, z))
  | Sum.inr (Sum.inr (x, y, z)) =>
      faceDifference z (fun k => c (x, y, k))

/-- SPECIFIED: P0 proposition for the Block 2.3 boundary-of-boundary gate. -/
def boundarySquaredZeroGoal : Prop :=
  ∀ m n p : Nat, ∀ c : VolumeChain3 m n p, ∀ e : CubeEdge m n p,
    boundary2_3d (boundary3 c) e = 0

/-- PROVED: the oriented boundary of every finite 3D volume boundary is zero. -/
theorem boundarySquaredZero : boundarySquaredZeroGoal := by
  intro m n p c e
  rcases e with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩
  · change faceDifference z (fun k => faceDifference y (fun j => c (x, j, k))) -
      faceDifference y (fun j => faceDifference z (fun k => c (x, j, k))) = 0
    rw [faceDifference_commute]
    omega
  · change -faceDifference z (fun k => faceDifference x (fun i => c (i, y, k))) +
      faceDifference x (fun i => faceDifference z (fun k => c (i, y, k))) = 0
    rw [faceDifference_commute]
    omega
  · change faceDifference y (fun j => faceDifference x (fun i => c (i, j, z))) -
      faceDifference x (fun i => faceDifference y (fun j => c (i, j, z))) = 0
    rw [faceDifference_commute]
    omega

/-- SPECIFIED: the six oriented boundary sides of the finite cubical carrier. -/
inductive CubeSide where
  | xLow | xHigh | yLow | yHigh | zLow | zHigh
  deriving DecidableEq

/-- SPECIFIED: side-local vertex address type, retaining the selected side. -/
def SideVertexAddress (m n p : Nat) : CubeSide → Type
  | .xLow | .xHigh => Fin (n + 1) × Fin (p + 1)
  | .yLow | .yHigh => Fin (m + 1) × Fin (p + 1)
  | .zLow | .zHigh => Fin (m + 1) × Fin (n + 1)

/-- SPECIFIED: side-local square address type, retaining the selected side. -/
def SideSquareAddress (m n p : Nat) : CubeSide → Type
  | .xLow | .xHigh => Fin n × Fin p
  | .yLow | .yHigh => Fin m × Fin p
  | .zLow | .zHigh => Fin m × Fin n

/-- SPECIFIED: a macro-side portal anchor and its side-local grid address. -/
structure MacroSideAnchor (m n p : Nat) where
  side : CubeSide
  address : SideVertexAddress m n p side

/-- SPECIFIED: a side-tagged square address on the cubical surface. -/
structure SurfaceSquareAddress (m n p : Nat) where
  side : CubeSide
  address : SideSquareAddress m n p side

/-- SPECIFIED: an interior local volume-cell address. -/
abbrev CubeInteriorAddress (m n p : Nat) := CubeCell m n p

/-- SPECIFIED: clamp a vertex coordinate to the adjacent finite cell range. -/
private def clampVertexToCell {n : Nat} (hn : 0 < n) (v : Fin (n + 1)) : Fin n :=
  ⟨min v.val (n - 1), by
    have hmin : min v.val (n - 1) ≤ n - 1 := Nat.min_le_right _ _
    omega⟩

/-- SPECIFIED: side-preserving map from a macro-side vertex anchor to an adjacent face square. -/
def macroSideToSquare {m n p : Nat} (hm : 0 < m) (hn : 0 < n) (hp : 0 < p)
    (a : MacroSideAnchor m n p) : SurfaceSquareAddress m n p := by
  cases a with
  | mk side address =>
    cases side with
    | xLow => exact ⟨.xLow, (clampVertexToCell hn address.1, clampVertexToCell hp address.2)⟩
    | xHigh => exact ⟨.xHigh, (clampVertexToCell hn address.1, clampVertexToCell hp address.2)⟩
    | yLow => exact ⟨.yLow, (clampVertexToCell hm address.1, clampVertexToCell hp address.2)⟩
    | yHigh => exact ⟨.yHigh, (clampVertexToCell hm address.1, clampVertexToCell hp address.2)⟩
    | zLow => exact ⟨.zLow, (clampVertexToCell hm address.1, clampVertexToCell hn address.2)⟩
    | zHigh => exact ⟨.zHigh, (clampVertexToCell hm address.1, clampVertexToCell hn address.2)⟩

/-- SPECIFIED: embed a side-local square coordinate into the adjacent layer of volume cells. -/
def sideSquareToCell {m n p : Nat} (hm : 0 < m) (hn : 0 < n) (hp : 0 < p)
    (side : CubeSide) : SideSquareAddress m n p side → CubeInteriorAddress m n p := by
  cases side with
  | xLow => intro a; exact (⟨0, hm⟩, a.1, a.2)
  | xHigh => intro a; exact (⟨m - 1, by omega⟩, a.1, a.2)
  | yLow => intro a; exact (a.1, ⟨0, hn⟩, a.2)
  | yHigh => intro a; exact (a.1, ⟨n - 1, by omega⟩, a.2)
  | zLow => intro a; exact (a.1, a.2, ⟨0, hp⟩)
  | zHigh => intro a; exact (a.1, a.2, ⟨p - 1, by omega⟩)

/-- PROVED: on any fixed side, distinct square coordinates embed as distinct volume cells. -/
theorem sideSquareToCell_injective {m n p : Nat} (hm : 0 < m) (hn : 0 < n) (hp : 0 < p)
    (side : CubeSide) : InjectiveMap (sideSquareToCell hm hn hp side) := by
  cases side with
  | xLow =>
      intro a b h
      rcases a with ⟨ay, az⟩
      rcases b with ⟨byy, bz⟩
      change ((⟨0, hm⟩ : Fin m), ay, az) = ((⟨0, hm⟩ : Fin m), byy, bz) at h
      cases h
      rfl
  | xHigh =>
      intro a b h
      rcases a with ⟨ay, az⟩
      rcases b with ⟨byy, bz⟩
      change ((⟨m - 1, by omega⟩ : Fin m), ay, az) =
        ((⟨m - 1, by omega⟩ : Fin m), byy, bz) at h
      cases h
      rfl
  | yLow =>
      intro a b h
      rcases a with ⟨ax, az⟩
      rcases b with ⟨bx, bz⟩
      change (ax, (⟨0, hn⟩ : Fin n), az) = (bx, (⟨0, hn⟩ : Fin n), bz) at h
      cases h
      rfl
  | yHigh =>
      intro a b h
      rcases a with ⟨ax, az⟩
      rcases b with ⟨bx, bz⟩
      change (ax, (⟨n - 1, by omega⟩ : Fin n), az) =
        (bx, (⟨n - 1, by omega⟩ : Fin n), bz) at h
      cases h
      rfl
  | zLow =>
      intro a b h
      rcases a with ⟨ax, ay⟩
      rcases b with ⟨bx, byy⟩
      change (ax, ay, (⟨0, hp⟩ : Fin p)) = (bx, byy, (⟨0, hp⟩ : Fin p)) at h
      cases h
      rfl
  | zHigh =>
      intro a b h
      rcases a with ⟨ax, ay⟩
      rcases b with ⟨bx, byy⟩
      change (ax, ay, (⟨p - 1, by omega⟩ : Fin p)) =
        (bx, byy, (⟨p - 1, by omega⟩ : Fin p)) at h
      cases h
      rfl

/-- SPECIFIED: side-tagged square to the local volume cell adjacent to that side. -/
def surfaceSquareToInterior {m n p : Nat} (hm : 0 < m) (hn : 0 < n) (hp : 0 < p)
    (a : SurfaceSquareAddress m n p) : CubeInteriorAddress m n p :=
  sideSquareToCell hm hn hp a.side a.address

/-- PROVED: coordinate equality determines a local cubic cell address uniquely. -/
theorem cubeInteriorAddress_ext {m n p : Nat} {a b : CubeInteriorAddress m n p}
    (hx : a.1 = b.1) (hy : a.2.1 = b.2.1) (hz : a.2.2 = b.2.2) : a = b := by
  rcases a with ⟨ax, ay, az⟩
  rcases b with ⟨bx, byy, bz⟩
  simp_all

/-- SPECIFIED: six-side square routing forgets which adjacent face produced a boundary cell. -/
def portalSquareToCell {m n p : Nat} (hm : 0 < m) (hn : 0 < n) (hp : 0 < p)
    (a : SurfaceSquareAddress m n p) : CubeInteriorAddress m n p :=
  surfaceSquareToInterior hm hn hp a

/-- PROVED: the all-side square-to-cell map is not injective on the one-cell cube. -/
theorem portalSquareToCell_not_injective_oneCell :
    ¬ InjectiveMap (portalSquareToCell (m := 1) (n := 1) (p := 1) (by omega) (by omega) (by omega)) := by
  intro h
  let a : SurfaceSquareAddress 1 1 1 := ⟨.xLow, (0, 0)⟩
  let b : SurfaceSquareAddress 1 1 1 := ⟨.yLow, (0, 0)⟩
  have hab : a ≠ b := by
    intro heq
    have hs := congrArg SurfaceSquareAddress.side heq
    cases hs
  have heq : portalSquareToCell (m := 1) (n := 1) (p := 1) (by omega) (by omega) (by omega) a =
      portalSquareToCell (m := 1) (n := 1) (p := 1) (by omega) (by omega) (by omega) b := by
    rfl
  exact hab (h heq)


/-- SPECIFIED: typed router record for the concrete three-stage maps. -/
structure PortalRouting3D (m n p : Nat) (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) where
  macroSideToSquare : MacroSideAnchor m n p → SurfaceSquareAddress m n p
  squareToInterior : SurfaceSquareAddress m n p → CubeInteriorAddress m n p

/-- SPECIFIED: canonical concrete route from macro-side vertex to local volume address. -/
def canonicalPortalRouting3D {m n p : Nat} (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) :
    PortalRouting3D m n p hm hn hp :=
  ⟨macroSideToSquare hm hn hp, surfaceSquareToInterior hm hn hp⟩

/-- SPECIFIED: composition of the two typed routing stages into a local volume address. -/
def routeMacroSideToInterior {m n p : Nat} (hm : 0 < m) (hn : 0 < n) (hp : 0 < p)
    (a : MacroSideAnchor m n p) : CubeInteriorAddress m n p :=
  surfaceSquareToInterior hm hn hp (macroSideToSquare hm hn hp a)

end Block2_3
