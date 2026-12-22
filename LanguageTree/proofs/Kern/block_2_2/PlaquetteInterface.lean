import DiscretePrelude

namespace Block2_2

/-- SPECIFIED: vertices of an `m` by `n` finite square grid. -/
abbrev GridVertex (m n : Nat) := Fin (m + 1) × Fin (n + 1)

/-- SPECIFIED: positively oriented horizontal edges, from left to right. -/
abbrev HorizontalEdge (m n : Nat) := Fin m × Fin (n + 1)

/-- SPECIFIED: positively oriented vertical edges, from bottom to top. -/
abbrev VerticalEdge (m n : Nat) := Fin (m + 1) × Fin n

/-- SPECIFIED: disjoint typed union of horizontal and vertical edge addresses. -/
abbrev GridEdge (m n : Nat) := HorizontalEdge m n ⊕ VerticalEdge m n

/-- SPECIFIED: square faces indexed by their lower-left corner. -/
abbrev Plaquette (m n : Nat) := Fin m × Fin n

/-- SPECIFIED: integer vertex, edge, and face chains on the finite grid. -/
abbrev VertexChain (m n : Nat) := GridVertex m n → Int
abbrev EdgeChain (m n : Nat) := GridEdge m n → Int
abbrev FaceChain (m n : Nat) := Plaquette m n → Int

/-- SPECIFIED: a grid vertex selected as lying on at least one grid side. -/
abbrev PortalAddress (m n : Nat) :=
  {v : GridVertex m n // v.1 = 0 ∨ v.1 = Fin.last m ∨
    v.2 = 0 ∨ v.2 = Fin.last n}

/-- SPECIFIED: injective square-field address map; the address is its lower-left index. -/
def plaquetteAddress {m n : Nat} (p : Plaquette m n) : Fin m × Fin n := p

/-- SPECIFIED: portal embedding of boundary addresses into grid vertices. -/
def portalEmbedding {m n : Nat} (p : PortalAddress m n) : GridVertex m n := p.1

/-- PROVED: square-field addresses are bijective with their declared coordinate carrier. -/
theorem plaquetteAddress_bijective {m n : Nat} :
    IsBijective (@plaquetteAddress m n) := by
  exact isBijective_of_twoSidedInverse
    (f := @plaquetteAddress m n) (g := fun p => p)
    (by intro p; rfl) (by intro p; rfl)

/-- PROVED: portal inclusion retains a unique boundary address. -/
theorem portalEmbedding_injective {m n : Nat} :
    ∀ p q, @portalEmbedding m n p = portalEmbedding q → p = q := by
  intro p q h
  exact Subtype.ext h

private def portalOrigin : PortalAddress 1 1 :=
  ⟨(0, 0), Or.inl rfl⟩

private def portalRightCorner : PortalAddress 1 1 :=
  ⟨(Fin.last 1, 0), Or.inr (Or.inl rfl)⟩

/-- PROVED: square addresses and grid portals cannot be bijective for the 1-by-1 grid. -/
theorem no_bijective_plaquette_to_portal_1x1 :
    ¬ ∃ f : Plaquette 1 1 → PortalAddress 1 1, IsBijective f := by
  intro h
  obtain ⟨f, hf⟩ := h
  obtain ⟨a, ha⟩ := hf.2 portalOrigin
  obtain ⟨b, hb⟩ := hf.2 portalRightCorner
  have hab : a = b := Subsingleton.elim _ _
  have hportals : portalOrigin = portalRightCorner := by
    calc
      portalOrigin = f a := ha.symm
      _ = f b := congrArg f hab
      _ = portalRightCorner := hb
  have hvalues := congrArg (fun p : PortalAddress 1 1 => p.1.1.val) hportals
  change 0 = 1 at hvalues
  omega

/-- PROVED: there is no family of square-to-portal bijections valid at every grid size. -/
theorem no_family_bijective_plaquette_to_portal :
    ¬ ∀ m n : Nat, ∃ f : Plaquette m n → PortalAddress m n, IsBijective f := by
  intro h
  obtain ⟨f, hf⟩ := h 1 1
  exact no_bijective_plaquette_to_portal_1x1 ⟨f, hf⟩

/-- SPECIFIED: boundary of an oriented edge chain, incoming minus outgoing incidence. -/
def boundary1 {m n : Nat} (c : EdgeChain m n) : VertexChain m n := fun v =>
  (if hx : 0 < v.1.val then
    c (Sum.inl (⟨v.1.val - 1, by have := v.1.isLt; omega⟩, v.2)) else 0) -
  (if hx : v.1.val < m then
    c (Sum.inl (⟨v.1.val, hx⟩, v.2)) else 0) +
  (if hy : 0 < v.2.val then
    c (Sum.inr (v.1, ⟨v.2.val - 1, by have := v.2.isLt; omega⟩)) else 0) -
  (if hy : v.2.val < n then
    c (Sum.inr (v.1, ⟨v.2.val, hy⟩)) else 0)

/-- SPECIFIED: oriented square boundary; bottom/right are positive and top/left negative. -/
def boundary2 {m n : Nat} (f : FaceChain m n) : EdgeChain m n :=
  fun e => match e with
  | Sum.inl h =>
      (if hj : h.2.val < n then f (h.1, ⟨h.2.val, hj⟩) else 0) -
      (if hj : 0 < h.2.val then f (h.1, ⟨h.2.val - 1, by have := h.2.isLt; omega⟩) else 0)
  | Sum.inr v =>
      (if hi : 0 < v.1.val then f (⟨v.1.val - 1, by have := v.1.isLt; omega⟩, v.2) else 0) -
      (if hi : v.1.val < m then f (⟨v.1.val, hi⟩, v.2) else 0)

/-- SPECIFIED: cyclic horizontal vertex reindexing on the finite address carrier. -/
def squareShiftX {m n : Nat} (f : VertexChain m n) : VertexChain m n := fun v =>
  f (finSuccMod m v.1, v.2)

/-- SPECIFIED: cyclic vertical vertex reindexing on the finite address carrier. -/
def squareShiftY {m n : Nat} (f : VertexChain m n) : VertexChain m n := fun v =>
  f (v.1, finSuccMod n v.2)

/-- SPECIFIED: inverse horizontal modular vertex shift. -/
def squareShiftXInv {m n : Nat} (f : VertexChain m n) : VertexChain m n := fun v =>
  f (finPredMod m v.1, v.2)

/-- SPECIFIED: inverse vertical modular vertex shift. -/
def squareShiftYInv {m n : Nat} (f : VertexChain m n) : VertexChain m n := fun v =>
  f (v.1, finPredMod n v.2)

/-- PROVED: horizontal shifts have both inverse compositions. -/
theorem squareShiftX_inverse_left {m n : Nat} (f : VertexChain m n) :
    squareShiftXInv (squareShiftX f) = f := by
  funext v
  rcases v with ⟨i, j⟩
  simp [squareShiftXInv, squareShiftX, finSuccMod_finPredMod]

theorem squareShiftX_inverse_right {m n : Nat} (f : VertexChain m n) :
    squareShiftX (squareShiftXInv f) = f := by
  funext v
  rcases v with ⟨i, j⟩
  simp [squareShiftXInv, squareShiftX, finPredMod_finSuccMod]

/-- PROVED: horizontal pullback shift is bijective, with its modular predecessor inverse. -/
theorem squareShiftX_bijective {m n : Nat} :
    IsBijective (@squareShiftX m n) := by
  apply isBijective_of_twoSidedInverse squareShiftX_inverse_left squareShiftX_inverse_right

/-- PROVED: vertical shifts have both inverse compositions. -/
theorem squareShiftY_inverse_left {m n : Nat} (f : VertexChain m n) :
    squareShiftYInv (squareShiftY f) = f := by
  funext v
  rcases v with ⟨i, j⟩
  simp [squareShiftYInv, squareShiftY, finSuccMod_finPredMod]

theorem squareShiftY_inverse_right {m n : Nat} (f : VertexChain m n) :
    squareShiftY (squareShiftYInv f) = f := by
  funext v
  rcases v with ⟨i, j⟩
  simp [squareShiftYInv, squareShiftY, finPredMod_finSuccMod]

/-- PROVED: vertical pullback shift is bijective, with its modular predecessor inverse. -/
theorem squareShiftY_bijective {m n : Nat} :
    IsBijective (@squareShiftY m n) := by
  apply isBijective_of_twoSidedInverse squareShiftY_inverse_left squareShiftY_inverse_right

/-- PROVED: independent horizontal and vertical pullbacks commute. -/
theorem squareShiftX_commute_squareShiftY {m n : Nat} (f : VertexChain m n) :
    squareShiftX (squareShiftY f) = squareShiftY (squareShiftX f) := by
  funext v
  rcases v with ⟨i, j⟩
  rfl

/-- PROVED: horizontal inverse and vertical successor shifts commute. -/
theorem squareShiftXInv_commute_squareShiftY {m n : Nat} (f : VertexChain m n) :
    squareShiftXInv (squareShiftY f) = squareShiftY (squareShiftXInv f) := by
  funext v
  rcases v with ⟨i, j⟩
  rfl

/-- PROVED: horizontal successor and vertical inverse shifts commute. -/
theorem squareShiftX_commute_squareShiftYInv {m n : Nat} (f : VertexChain m n) :
    squareShiftX (squareShiftYInv f) = squareShiftYInv (squareShiftX f) := by
  funext v
  rcases v with ⟨i, j⟩
  rfl

/-- PROVED: the two inverse coordinate shifts commute. -/
theorem squareShiftXInv_commute_squareShiftYInv {m n : Nat} (f : VertexChain m n) :
    squareShiftXInv (squareShiftYInv f) = squareShiftYInv (squareShiftXInv f) := by
  funext v
  rcases v with ⟨i, j⟩
  rfl

/-- SPECIFIED: periodic five-point vertex operator over integer chains. -/
def squareLaplacianX {m n : Nat} (f : VertexChain m n) : VertexChain m n := fun v =>
  f (finSuccMod m v.1, v.2) + f (finPredMod m v.1, v.2) - f v - f v

/-- SPECIFIED: vertical component of the periodic five-point vertex operator. -/
def squareLaplacianY {m n : Nat} (f : VertexChain m n) : VertexChain m n := fun v =>
  f (v.1, finSuccMod n v.2) + f (v.1, finPredMod n v.2) - f v - f v

/-- SPECIFIED: periodic five-point vertex operator over integer chains. -/
def squareLaplacian {m n : Nat} (f : VertexChain m n) : VertexChain m n := fun v =>
  f (finSuccMod m v.1, v.2) + f (finPredMod m v.1, v.2) +
  f (v.1, finSuccMod n v.2) + f (v.1, finPredMod n v.2) - f v - f v - f v - f v

/-- PROVED: the periodic five-point operator is the sum of its two coordinate parts. -/
theorem squareLaplacian_eq_axes {m n : Nat} (f : VertexChain m n) :
    squareLaplacian f = fun v => squareLaplacianX f v + squareLaplacianY f v := by
  funext v
  simp [squareLaplacian, squareLaplacianX, squareLaplacianY]
  omega

/-- PROVED: the periodic five-point operator commutes with the horizontal shift. -/
theorem squareLaplacian_commute_squareShiftX {m n : Nat} (f : VertexChain m n) :
    squareLaplacian (squareShiftX f) = squareShiftX (squareLaplacian f) := by
  funext v
  rcases v with ⟨i, j⟩
  simp [squareLaplacian, squareShiftX, finSuccMod_finPredMod, finPredMod_finSuccMod]

/-- PROVED: the periodic five-point operator commutes with the vertical shift. -/
theorem squareLaplacian_commute_squareShiftY {m n : Nat} (f : VertexChain m n) :
    squareLaplacian (squareShiftY f) = squareShiftY (squareLaplacian f) := by
  funext v
  rcases v with ⟨i, j⟩
  simp [squareLaplacian, squareShiftY, finSuccMod_finPredMod, finPredMod_finSuccMod]

/-- SPECIFIED: integer pairing on periodic vertex chains. -/
def squareTotal {m n : Nat} (f : VertexChain m n) : Int :=
  sumFinInt (n + 1) (fun j =>
    sumFinInt (m + 1) (fun i => f (i, j)))

/-- SPECIFIED: integer pairing on periodic vertex chains. -/
def squareInnerProduct {m n : Nat} (f g : VertexChain m n) : Int :=
  sumFinInt (n + 1) (fun j =>
    sumFinInt (m + 1) (fun i => f (i, j) * g (i, j)))

/-- PROVED: cyclic horizontal reindexing preserves the grid sum. -/
theorem squareSum_shiftX {m n : Nat} (f : VertexChain m n) :
    squareTotal (squareShiftX f) = squareTotal f := by
  unfold squareTotal squareShiftX
  apply congrArg (sumFinInt (n + 1))
  funext j
  exact sumFinInt_finSuccMod_shift m (fun i => f (i, j))

/-- PROVED: cyclic vertical reindexing preserves the grid sum. -/
theorem squareSum_shiftY {m n : Nat} (f : VertexChain m n) :
    squareTotal (squareShiftY f) = squareTotal f := by
  unfold squareTotal squareShiftY
  exact sumFinInt_finSuccMod_shift n
    (fun j => sumFinInt (m + 1) (fun i => f (i, j)))

/-- PROVED: translating both factors horizontally transfers the shift to the inverse factor. -/
theorem squareInnerProduct_shiftX {m n : Nat} (f g : VertexChain m n) :
    squareInnerProduct (squareShiftX f) g = squareInnerProduct f (squareShiftXInv g) := by
  unfold squareInnerProduct squareShiftX squareShiftXInv
  apply congrArg (sumFinInt (n + 1))
  funext j
  have h := sumFinInt_finSuccMod_shift m (fun i => f (i, j) * g (finPredMod m i, j))
  simpa [finPredMod_finSuccMod] using h

/-- PROVED: translating both factors vertically transfers the shift to the inverse factor. -/
theorem squareInnerProduct_shiftY {m n : Nat} (f g : VertexChain m n) :
    squareInnerProduct (squareShiftY f) g = squareInnerProduct f (squareShiftYInv g) := by
  unfold squareInnerProduct squareShiftY squareShiftYInv
  have h := sumFinInt_finSuccMod_shift n
    (fun j => sumFinInt (m + 1) (fun i => f (i, j) * g (i, finPredMod n j)))
  simpa [finPredMod_finSuccMod] using h

/-- PROVED: shifting the second factor horizontally transfers the shift backwards. -/
theorem squareInnerProduct_shiftX_right {m n : Nat} (f g : VertexChain m n) :
    squareInnerProduct f (squareShiftX g) = squareInnerProduct (squareShiftXInv f) g := by
  unfold squareInnerProduct squareShiftX squareShiftXInv
  apply congrArg (sumFinInt (n + 1))
  funext j
  have h := sumFinInt_finSuccMod_shift m
    (fun i => f (finPredMod m i, j) * g (i, j))
  simpa [finPredMod_finSuccMod] using h

/-- PROVED: inverse-shifting the second factor horizontally transfers the shift forwards. -/
theorem squareInnerProduct_shiftXInv_right {m n : Nat} (f g : VertexChain m n) :
    squareInnerProduct f (squareShiftXInv g) = squareInnerProduct (squareShiftX f) g := by
  unfold squareInnerProduct squareShiftX squareShiftXInv
  apply congrArg (sumFinInt (n + 1))
  funext j
  have h := sumFinInt_finPredMod_shift m (fun i => f (finSuccMod m i, j) * g (i, j))
  simpa [finSuccMod_finPredMod] using h

/-- PROVED: shifting the second factor vertically transfers the shift backwards. -/
theorem squareInnerProduct_shiftY_right {m n : Nat} (f g : VertexChain m n) :
    squareInnerProduct f (squareShiftY g) = squareInnerProduct (squareShiftYInv f) g := by
  unfold squareInnerProduct squareShiftY squareShiftYInv
  have h := sumFinInt_finSuccMod_shift n
    (fun j => sumFinInt (m + 1) (fun i => f (i, finPredMod n j) * g (i, j)))
  simpa [finPredMod_finSuccMod] using h

/-- PROVED: inverse-shifting the second factor vertically transfers the shift forwards. -/
theorem squareInnerProduct_shiftYInv_right {m n : Nat} (f g : VertexChain m n) :
    squareInnerProduct f (squareShiftYInv g) = squareInnerProduct (squareShiftY f) g := by
  unfold squareInnerProduct squareShiftY squareShiftYInv
  have h := sumFinInt_finPredMod_shift n
    (fun j => sumFinInt (m + 1) (fun i => f (i, finSuccMod n j) * g (i, j)))
  simpa [finSuccMod_finPredMod] using h

/-- PROVED: the periodic vertex pairing is symmetric. -/
theorem squareInnerProduct_comm {m n : Nat} (f g : VertexChain m n) :
    squareInnerProduct f g = squareInnerProduct g f := by
  simp [squareInnerProduct, Int.mul_comm]

/-- PROVED: the pairing is additive in the second coordinate. -/
theorem squareInnerProduct_add_right {m n : Nat} (f g h : VertexChain m n) :
    squareInnerProduct f (fun v => g v + h v) =
      squareInnerProduct f g + squareInnerProduct f h := by
  simp [squareInnerProduct, Int.mul_add, sumFinInt_add]

/-- PROVED: the pairing is additive in the first coordinate. -/
theorem squareInnerProduct_add_left {m n : Nat} (f g h : VertexChain m n) :
    squareInnerProduct (fun v => f v + g v) h =
      squareInnerProduct f h + squareInnerProduct g h := by
  simp [squareInnerProduct, Int.add_mul, sumFinInt_add]

/-- PROVED: subtraction in the second coordinate subtracts pairings. -/
theorem squareInnerProduct_sub_right {m n : Nat} (f g h : VertexChain m n) :
    squareInnerProduct f (fun v => g v - h v) =
      squareInnerProduct f g - squareInnerProduct f h := by
  simp [squareInnerProduct, Int.mul_sub, sumFinInt_sub]

/-- PROVED: subtraction in the first coordinate subtracts pairings. -/
theorem squareInnerProduct_sub_left {m n : Nat} (f g h : VertexChain m n) :
    squareInnerProduct (fun v => f v - g v) h =
      squareInnerProduct f h - squareInnerProduct g h := by
  simp [squareInnerProduct, Int.sub_mul, sumFinInt_sub]

/-- SPECIFIED: horizontal squared-difference sum on the periodic vertex carrier. -/
def squareEnergyX {m n : Nat} (f : VertexChain m n) : Int :=
  squareInnerProduct (fun v => squareShiftX f v - f v)
    (fun v => squareShiftX f v - f v)

/-- SPECIFIED: vertical squared-difference sum on the periodic vertex carrier. -/
def squareEnergyY {m n : Nat} (f : VertexChain m n) : Int :=
  squareInnerProduct (fun v => squareShiftY f v - f v)
    (fun v => squareShiftY f v - f v)

private theorem int_square_nonneg (z : Int) : 0 ≤ z * z := by
  by_cases hz : 0 ≤ z
  · exact Int.mul_nonneg hz hz
  · have hn : 0 ≤ -z := by omega
    have hs := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at hs
    exact hs

/-- PROVED: horizontal squared differences have nonnegative total. -/
theorem squareEnergyX_nonneg {m n : Nat} (f : VertexChain m n) :
    0 ≤ squareEnergyX f := by
  unfold squareEnergyX squareInnerProduct
  apply sumFinInt_nonneg
  intro j
  apply sumFinInt_nonneg
  intro i
  exact int_square_nonneg _

/-- PROVED: vertical squared differences have nonnegative total. -/
theorem squareEnergyY_nonneg {m n : Nat} (f : VertexChain m n) :
    0 ≤ squareEnergyY f := by
  unfold squareEnergyY squareInnerProduct
  apply sumFinInt_nonneg
  intro j
  apply sumFinInt_nonneg
  intro i
  exact int_square_nonneg _

/-- PROVED: the horizontal Laplacian pairing is the negative horizontal energy. -/
theorem squareInnerProduct_lapX {m n : Nat} (f : VertexChain m n) :
    squareInnerProduct f (squareLaplacianX f) =
        -squareEnergyX f := by
  let a := squareInnerProduct f (squareShiftX f)
  let b := squareInnerProduct f (squareShiftXInv f)
  let q := squareInnerProduct f f
  have hab : a = b := by
    dsimp [a, b]
    calc
      squareInnerProduct f (squareShiftX f) = squareInnerProduct (squareShiftXInv f) f :=
        squareInnerProduct_shiftX_right f f
      _ = squareInnerProduct f (squareShiftXInv f) := squareInnerProduct_comm _ _
  have hnorm : squareInnerProduct (squareShiftX f) (squareShiftX f) = q := by
    dsimp [q]
    rw [squareInnerProduct_shiftX, squareShiftX_inverse_left]
  have hcross : squareInnerProduct (squareShiftX f) f = b := by
    dsimp [b]
    exact squareInnerProduct_shiftX f f
  have ha : squareInnerProduct f (squareShiftX f) = a := rfl
  have henergy : squareEnergyX f = q - b - a + q := by
    dsimp [squareEnergyX]
    rw [squareInnerProduct_sub_left, squareInnerProduct_sub_right,
      squareInnerProduct_sub_right]
    rw [hnorm, hcross, ha]
    omega
  calc
    squareInnerProduct f (squareLaplacianX f) = a + b - q - q := by
      unfold squareLaplacianX
      simp only [squareInnerProduct_add_right, squareInnerProduct_sub_right]
      change squareInnerProduct f (squareShiftX f) +
        squareInnerProduct f (squareShiftXInv f) -
        squareInnerProduct f f - squareInnerProduct f f = _
      dsimp [a, b, q]
    _ = -squareEnergyX f := by
      rw [hab, henergy]
      omega

/-- PROVED: the vertical Laplacian pairing is the negative vertical energy. -/
theorem squareInnerProduct_lapY {m n : Nat} (f : VertexChain m n) :
    squareInnerProduct f (squareLaplacianY f) =
        -squareEnergyY f := by
  let a := squareInnerProduct f (squareShiftY f)
  let b := squareInnerProduct f (squareShiftYInv f)
  let q := squareInnerProduct f f
  have hab : a = b := by
    dsimp [a, b]
    calc
      squareInnerProduct f (squareShiftY f) = squareInnerProduct (squareShiftYInv f) f :=
        squareInnerProduct_shiftY_right f f
      _ = squareInnerProduct f (squareShiftYInv f) := squareInnerProduct_comm _ _
  have hnorm : squareInnerProduct (squareShiftY f) (squareShiftY f) = q := by
    dsimp [q]
    rw [squareInnerProduct_shiftY, squareShiftY_inverse_left]
  have hcross : squareInnerProduct (squareShiftY f) f = b := by
    dsimp [b]
    exact squareInnerProduct_shiftY f f
  have ha : squareInnerProduct f (squareShiftY f) = a := rfl
  have henergy : squareEnergyY f = q - b - a + q := by
    dsimp [squareEnergyY]
    rw [squareInnerProduct_sub_left, squareInnerProduct_sub_right,
      squareInnerProduct_sub_right]
    rw [hnorm, hcross, ha]
    omega
  calc
    squareInnerProduct f (squareLaplacianY f) = a + b - q - q := by
      unfold squareLaplacianY
      simp only [squareInnerProduct_add_right, squareInnerProduct_sub_right]
      change squareInnerProduct f (squareShiftY f) +
        squareInnerProduct f (squareShiftYInv f) -
        squareInnerProduct f f - squareInnerProduct f f = _
      dsimp [a, b, q]
    _ = -squareEnergyY f := by
      rw [hab, henergy]
      omega

/-- PROVED: the full periodic Laplacian pairing is the negative sum of coordinate energies. -/
theorem squareInnerProduct_laplacian_energy {m n : Nat} (f : VertexChain m n) :
    squareInnerProduct f (squareLaplacian f) =
      -(squareEnergyX f + squareEnergyY f) := by
  have hsplit : squareInnerProduct f (squareLaplacian f) =
      squareInnerProduct f (squareLaplacianX f) + squareInnerProduct f (squareLaplacianY f) := by
    rw [squareLaplacian_eq_axes]
    simp only [squareInnerProduct_add_right]
  rw [hsplit, squareInnerProduct_lapX, squareInnerProduct_lapY]
  omega

/-- PROVED: the periodic five-point operator is symmetric for the grid pairing. -/
theorem squareLaplacian_symmetric {m n : Nat} (f g : VertexChain m n) :
    squareInnerProduct f (squareLaplacian g) =
      squareInnerProduct (squareLaplacian f) g := by
  unfold squareLaplacian
  simp only [squareInnerProduct_add_right,
    squareInnerProduct_sub_right, squareInnerProduct_add_left,
    squareInnerProduct_sub_left]
  have hx : squareInnerProduct f (squareShiftX g) =
      squareInnerProduct (squareShiftXInv f) g := squareInnerProduct_shiftX_right f g
  have hxi : squareInnerProduct f (squareShiftXInv g) =
      squareInnerProduct (squareShiftX f) g := squareInnerProduct_shiftXInv_right f g
  have hy : squareInnerProduct f (squareShiftY g) =
      squareInnerProduct (squareShiftYInv f) g := squareInnerProduct_shiftY_right f g
  have hyi : squareInnerProduct f (squareShiftYInv g) =
      squareInnerProduct (squareShiftY f) g := squareInnerProduct_shiftYInv_right f g
  have hx' : squareInnerProduct f (fun v => g (finSuccMod m v.1, v.2)) =
      squareInnerProduct (fun v => f (finPredMod m v.1, v.2)) g := by
    simpa [squareShiftX, squareShiftXInv] using hx
  have hxi' : squareInnerProduct f (fun v => g (finPredMod m v.1, v.2)) =
      squareInnerProduct (fun v => f (finSuccMod m v.1, v.2)) g := by
    simpa [squareShiftX, squareShiftXInv] using hxi
  have hy' : squareInnerProduct f (fun v => g (v.1, finSuccMod n v.2)) =
      squareInnerProduct (fun v => f (v.1, finPredMod n v.2)) g := by
    simpa [squareShiftY, squareShiftYInv] using hy
  have hyi' : squareInnerProduct f (fun v => g (v.1, finPredMod n v.2)) =
      squareInnerProduct (fun v => f (v.1, finSuccMod n v.2)) g := by
    simpa [squareShiftY, squareShiftYInv] using hyi
  rw [hx', hxi', hy', hyi']
  omega

/-- PROVED: the periodic five-point operator annihilates every constant chain. -/
theorem squareLaplacian_constant_zero {m n : Nat} (c : Int) :
    @squareLaplacian m n (fun _ : GridVertex m n => c) =
      (fun _ : GridVertex m n => 0) := by
  funext _
  simp [squareLaplacian]

/-- PROVED: the periodic five-point operator has exactly the constant chains in its kernel. -/
theorem squareLaplacian_zero_iff_constant {m n : Nat} (f : VertexChain m n) :
    squareLaplacian f = (fun _ => 0) ↔ ∃ c : Int, ∀ v, f v = c := by
  constructor
  · intro hL
    have hpair : squareInnerProduct f (squareLaplacian f) = 0 := by
      rw [hL]
      simp [squareInnerProduct, sumFinInt_zero]
    have henergy := squareInnerProduct_laplacian_energy f
    rw [hpair] at henergy
    have hEx : squareEnergyX f = 0 := by
      have hx := squareEnergyX_nonneg f
      have hy := squareEnergyY_nonneg f
      omega
    have hEy : squareEnergyY f = 0 := by omega
    have hrowsX : ∀ j : Fin (n + 1),
        sumFinInt (m + 1) (fun i : Fin (m + 1) =>
          (squareShiftX f (i, j) - f (i, j)) *
            (squareShiftX f (i, j) - f (i, j))) = 0 := by
      have := sumFinInt_nonneg_eq_zero (n + 1)
        (fun j => sumFinInt (m + 1) (fun i =>
          (squareShiftX f (i, j) - f (i, j)) *
            (squareShiftX f (i, j) - f (i, j))))
        (by intro j; apply sumFinInt_nonneg; intro i; exact int_square_nonneg _)
        hEx
      exact this
    have hrowsY : ∀ i : Fin (m + 1),
        sumFinInt (n + 1) (fun j : Fin (n + 1) =>
          (squareShiftY f (i, j) - f (i, j)) *
            (squareShiftY f (i, j) - f (i, j))) = 0 := by
      have hswap := sumFinInt_swap (n + 1) (m + 1) (fun j i =>
        (squareShiftY f (i, j) - f (i, j)) *
          (squareShiftY f (i, j) - f (i, j)))
      unfold squareEnergyY squareInnerProduct at hEy
      rw [hswap] at hEy
      have := sumFinInt_nonneg_eq_zero (m + 1)
        (fun i => sumFinInt (n + 1) (fun j =>
          (squareShiftY f (i, j) - f (i, j)) *
            (squareShiftY f (i, j) - f (i, j))))
        (by intro i; apply sumFinInt_nonneg; intro j; exact int_square_nonneg _)
        hEy
      exact this
    have hxedge : ∀ i : Fin m, ∀ j : Fin (n + 1),
        f (i.succ, j) = f (i.castSucc, j) := by
      intro i j
      have hz := sumFinInt_nonneg_eq_zero (m + 1)
        (fun k : Fin (m + 1) =>
          (squareShiftX f (k, j) - f (k, j)) *
            (squareShiftX f (k, j) - f (k, j)))
        (by intro k; exact int_square_nonneg _)
        (hrowsX j)
      have hs := hz i.castSucc
      change (squareShiftX f (i.castSucc, j) - f (i.castSucc, j)) *
        (squareShiftX f (i.castSucc, j) - f (i.castSucc, j)) = 0 at hs
      have hdiff := (Int.mul_eq_zero.mp hs).elim (fun h => h) (fun h => h)
      dsimp [squareShiftX] at hdiff
      rw [finSuccMod_castSucc] at hdiff
      exact Int.sub_eq_zero.mp hdiff
    have hyedge : ∀ i : Fin (m + 1), ∀ j : Fin n,
        f (i, j.succ) = f (i, j.castSucc) := by
      intro i j
      have hz := sumFinInt_nonneg_eq_zero (n + 1)
        (fun k : Fin (n + 1) =>
          (squareShiftY f (i, k) - f (i, k)) *
            (squareShiftY f (i, k) - f (i, k)))
        (by intro k; exact int_square_nonneg _)
        (hrowsY i)
      have hs := hz j.castSucc
      change (squareShiftY f (i, j.castSucc) - f (i, j.castSucc)) *
        (squareShiftY f (i, j.castSucc) - f (i, j.castSucc)) = 0 at hs
      have hdiff := (Int.mul_eq_zero.mp hs).elim (fun h => h) (fun h => h)
      dsimp [squareShiftY] at hdiff
      rw [finSuccMod_castSucc] at hdiff
      exact Int.sub_eq_zero.mp hdiff
    have hxconst : ∀ i : Fin (m + 1), ∀ j : Fin (n + 1),
        f (i, j) = f (0, j) := by
      intro i
      induction i using Fin.induction with
      | zero => intro j; rfl
      | succ i ih =>
        intro j
        exact (hxedge i j).trans (ih j)
    have hyconst : ∀ i : Fin (m + 1), ∀ j : Fin (n + 1),
        f (i, j) = f (i, 0) := by
      intro i j
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih => exact (hyedge i j).trans ih
    refine ⟨f (0, 0), ?_⟩
    intro v
    rcases v with ⟨i, j⟩
    calc
      f (i, j) = f (0, j) := hxconst i j
      _ = f (0, 0) := hyconst 0 j
  · rintro ⟨c, hc⟩
    have hfun : f = fun _ => c := funext hc
    rw [hfun, squareLaplacian_constant_zero]

/-- SPECIFIED: boundary-squared-zero statement for every finite grid. -/
def boundarySquaredZeroGoal : Prop :=
  ∀ m n : Nat, ∀ f : FaceChain m n, ∀ v : GridVertex m n,
    boundary1 (boundary2 f) v = 0

/-- PROVED: the oriented plaquette boundary has zero vertex boundary. -/
theorem boundarySquaredZero : boundarySquaredZeroGoal := by
  intro m n f v
  rcases v with ⟨x, y⟩
  change boundary1 (boundary2 f) (x, y) = 0
  by_cases hx0 : 0 < x.val <;> by_cases hxm : x.val < m <;>
    by_cases hy0 : 0 < y.val <;> by_cases hym : y.val < n <;>
      simp [boundary1, boundary2, hx0, hxm, hy0, hym] <;> omega

end Block2_2
