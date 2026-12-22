import Block6_1.HodgeRuptureContract

/-!
Normalization layers for the finite B6.2 carrier, bound to B4's exact
ordered-tuple boundaries. Edge, triangle, repeated-tetrahedron, and general
coefficientwise degree-3 boundary-descent contracts are formalized below.
-/

namespace Block6_1

open Block4_1

abbrev B62NormVertex := GridVertex3 2 2 2
abbrev B62NormEdge := EdgeSimplex3 2 2 2
abbrev B62NormTriangle := TriangleSimplex3 2 2 2
abbrev B62NormTetra := TetraSimplex3 2 2 2

/-- A fixed lexicographic-compatible integer code for the 3×3×3 vertices. -/
def b62NormVertexCode (x : B62NormVertex) : Nat :=
  x.1.val * 9 + x.2.1.val * 3 + x.2.2.val

/-- The code is injective on the declared 3×3×3 vertex type. -/
theorem b62NormVertexCode_injective {x y : B62NormVertex}
    (h : b62NormVertexCode x = b62NormVertexCode y) : x = y := by
  change x.1.val * 9 + x.2.1.val * 3 + x.2.2.val =
    y.1.val * 9 + y.2.1.val * 3 + y.2.2.val at h
  apply Prod.ext
  · apply Fin.ext
    omega
  · apply Prod.ext
    · apply Fin.ext
      omega
    · apply Fin.ext
      omega

/-- Normalize one ordered edge into the canonical vertex order. A degenerate
edge maps to the zero chain; reversing an edge contributes coefficient −1. -/
def b62NormalizeEdgeTerms (e : B62NormEdge) : List (Int × B62NormEdge) :=
  if e.1 = e.2 then [] else
  if b62NormVertexCode e.1 < b62NormVertexCode e.2 then [(1, e)]
  else [(-1, (e.2, e.1))]

def b62NormalizeEdge (e : B62NormEdge) : IntegerChain B62NormEdge :=
  ⟨b62NormalizeEdgeTerms e⟩

/-- Exact coefficient formula for the one-edge normalization list. -/
theorem b62_normalize_edge_terms_coefficient (e target : B62NormEdge) :
    (b62NormalizeEdgeTerms e).foldl
      (fun acc image => if image.2 = target then acc + image.1 else acc) 0 =
    if e.1 = e.2 then 0 else
    if b62NormVertexCode e.1 < b62NormVertexCode e.2 then
      if e = target then 1 else 0
    else if (e.2, e.1) = target then -1 else 0 := by
  rcases e with ⟨a, b⟩
  by_cases hab : a = b
  · subst b
    simp [b62NormalizeEdgeTerms]
  · by_cases hlt : b62NormVertexCode a < b62NormVertexCode b
    · simp [b62NormalizeEdgeTerms, hab, hlt]
    · have hgt : b62NormVertexCode b < b62NormVertexCode a := by
        have hne : b62NormVertexCode a ≠ b62NormVertexCode b := by
          intro heq
          exact hab (b62NormVertexCode_injective heq)
        omega
      simp [b62NormalizeEdgeTerms, hab, hlt, hgt]

/-- Reversing an edge negates every coefficient of its normalized image. -/
theorem b62_normalize_edge_antisymmetric
    (a b : B62NormVertex) (target : B62NormEdge) :
    (b62NormalizeEdgeTerms (a, b)).foldl
        (fun acc image => if image.2 = target then acc + image.1 else acc) 0 +
    (b62NormalizeEdgeTerms (b, a)).foldl
        (fun acc image => if image.2 = target then acc + image.1 else acc) 0 = 0 := by
  rw [b62_normalize_edge_terms_coefficient, b62_normalize_edge_terms_coefficient]
  by_cases hab : a = b
  · subst b
    simp
  · by_cases hlt : b62NormVertexCode a < b62NormVertexCode b
    · have hnot : ¬ b62NormVertexCode b < b62NormVertexCode a := by omega
      have hba : b ≠ a := fun h => hab h.symm
      by_cases ht : (a, b) = target <;> simp [hab, hba, hlt, hnot, ht]
    · have hgt : b62NormVertexCode b < b62NormVertexCode a := by
        have hne : b62NormVertexCode a ≠ b62NormVertexCode b := by
          intro heq
          exact hab (b62NormVertexCode_injective heq)
        omega
      have hnot : ¬ b62NormVertexCode a < b62NormVertexCode b := hlt
      have hba : b ≠ a := fun h => hab h.symm
      by_cases ht : (b, a) = target <;> simp [hab, hba, hlt, hgt, hnot, ht]

private def b62EdgeUnit (e : B62NormEdge) : IntegerChain B62NormEdge :=
  ⟨[(1, e)]⟩

/-- Deterministic sorting network for three vertices under the finite grid code. -/
def b62SortTriangle (t : B62NormTriangle) : B62NormTriangle :=
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  if b62NormVertexCode a ≤ b62NormVertexCode b then
    if b62NormVertexCode b ≤ b62NormVertexCode c then (a, b, c)
    else if b62NormVertexCode a ≤ b62NormVertexCode c then (a, c, b)
    else (c, a, b)
  else
    if b62NormVertexCode a ≤ b62NormVertexCode c then (b, a, c)
    else if b62NormVertexCode b ≤ b62NormVertexCode c then (b, c, a)
    else (c, b, a)

/-- Sign of the sorting permutation, with repeated-vertex tuples assigned zero. -/
def b62TriangleOrientation (t : B62NormTriangle) : Int :=
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  if a = b ∨ a = c ∨ b = c then 0 else
  if b62NormVertexCode a ≤ b62NormVertexCode b then
    if b62NormVertexCode b ≤ b62NormVertexCode c then 1
    else if b62NormVertexCode a ≤ b62NormVertexCode c then -1 else 1
  else
    if b62NormVertexCode a ≤ b62NormVertexCode c then -1
    else if b62NormVertexCode b ≤ b62NormVertexCode c then 1 else -1

/-- A raw triangle maps to its canonical ordered key with permutation sign;
degenerate tuples map to the zero chain. -/
def b62NormalizeTriangleTerms (t : B62NormTriangle) : List (Int × B62NormTriangle) :=
  if b62TriangleOrientation t = 0 then []
  else [(b62TriangleOrientation t, b62SortTriangle t)]

def b62NormalizeTriangle (t : B62NormTriangle) : IntegerChain B62NormTriangle :=
  ⟨b62NormalizeTriangleTerms t⟩

/-- One compare/swap step and its swap bit for the four-vertex sorting network. -/
def b62CompareSwapVertices (x y : B62NormVertex) :
    (B62NormVertex × B62NormVertex) × Bool :=
  if b62NormVertexCode x ≤ b62NormVertexCode y then ((x, y), false)
  else ((y, x), true)

/-- Five-comparator sorting network for four vertex codes. -/
def b62SortTetrahedron (t : B62NormTetra) : B62NormTetra :=
  let ab := b62CompareSwapVertices t.1 t.2.1
  let cd := b62CompareSwapVertices t.2.2.1 t.2.2.2
  let ac := b62CompareSwapVertices ab.1.1 cd.1.1
  let bd := b62CompareSwapVertices ab.1.2 cd.1.2
  let bc := b62CompareSwapVertices bd.1.1 ac.1.2
  (ac.1.1, bc.1.1, bc.1.2, bd.1.2)

/-- Product of comparator signs is the parity of the sorting permutation. -/
def b62TetrahedronSortSign (t : B62NormTetra) : Int :=
  let ab := b62CompareSwapVertices t.1 t.2.1
  let cd := b62CompareSwapVertices t.2.2.1 t.2.2.2
  let ac := b62CompareSwapVertices ab.1.1 cd.1.1
  let bd := b62CompareSwapVertices ab.1.2 cd.1.2
  let bc := b62CompareSwapVertices bd.1.1 ac.1.2
  (if ab.2 then -1 else 1) * (if cd.2 then -1 else 1) *
  (if ac.2 then -1 else 1) * (if bd.2 then -1 else 1) *
  (if bc.2 then -1 else 1)

/-- Repeated-vertex tetrahedra map to zero; otherwise use the comparator parity. -/
def b62TetrahedronOrientation (t : B62NormTetra) : Int :=
  let a := t.1
  let b := t.2.1
  let c := t.2.2.1
  let d := t.2.2.2
  if a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d then 0
  else b62TetrahedronSortSign t

/-- Canonical tetrahedron key with the sorting permutation coefficient. -/
def b62NormalizeTetrahedronTerms (t : B62NormTetra) :
    List (Int × B62NormTetra) :=
  if b62TetrahedronOrientation t = 0 then []
  else [(b62TetrahedronOrientation t, b62SortTetrahedron t)]

def b62NormalizeTetrahedron (t : B62NormTetra) :
    IntegerChain B62NormTetra := ⟨b62NormalizeTetrahedronTerms t⟩

/-- Extend the edge normalizer linearly over a finite integer chain. -/
private theorem b62_foldl_bind_map {α β γ δ}
    (xs : List α) (f : α → List β) (g : α → β → γ)
    (step : γ → Int × δ) (init : Int)
    (coeff : Int → (Int × δ) → Int) :
    List.foldl coeff init
        (xs.bind fun a => (f a).map fun b => step (g a b)) =
      xs.foldl (fun acc a =>
        (f a).foldl (fun inner b => coeff inner (step (g a b))) acc) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons a xs ih =>
      rw [List.bind_cons, List.foldl_append, List.foldl_map]
      simp only [List.foldl]
      rw [ih]

/-- Apply tetrahedron normalization linearly to a finite integer chain. The
list representation retains contributions, while `chainCoefficient` below
performs the canonical-key aggregation. -/
def b62NormalizeTetrahedronChain
    (c : IntegerChain B62NormTetra) : IntegerChain B62NormTetra :=
  ⟨c.terms.bind fun term =>
    (b62NormalizeTetrahedronTerms term.2).map fun image =>
      (term.1 * image.1, image.2)⟩

/-- Exact fold expansion for the coefficient at one canonical tetrahedron key.
Contributions from distinct input terms that normalize to the same key are
added by the fold, including cancellation of opposite orientations. -/
theorem b62_normalize_tetrahedronChain_coefficient
    (c : IntegerChain B62NormTetra) (t : B62NormTetra) :
    chainCoefficient (b62NormalizeTetrahedronChain c) t =
      c.terms.foldl (fun acc term =>
        (b62NormalizeTetrahedronTerms term.2).foldl
          (fun inner image =>
            if image.2 = t then inner + term.1 * image.1 else inner) acc) 0 := by
  simpa [chainCoefficient, b62NormalizeTetrahedronChain] using
    (b62_foldl_bind_map (xs := c.terms)
      (f := fun term => b62NormalizeTetrahedronTerms term.2)
      (g := fun term image => (term.1 * image.1, image.2))
      (step := id) (init := 0)
      (coeff := fun acc image =>
        if image.2 = t then acc + image.1 else acc))

def b62NormalizeEdgeChain (c : IntegerChain B62NormEdge) : IntegerChain B62NormEdge :=
  ⟨c.terms.bind fun term =>
    (b62NormalizeEdgeTerms term.2).map fun image => (term.1 * image.1, image.2)⟩

/-- Coefficient expansion for edge normalization over the nested B4 boundary
lists. This turns the bind/map representation into a fold over each image. -/
theorem b62_normalize_edgeChain_coefficient
    (c : IntegerChain B62NormEdge) (e : B62NormEdge) :
    chainCoefficient (b62NormalizeEdgeChain c) e =
      c.terms.foldl (fun acc term =>
        (b62NormalizeEdgeTerms term.2).foldl
          (fun inner image =>
            if image.2 = e then inner + term.1 * image.1 else inner) acc) 0 := by
  simpa [chainCoefficient, b62NormalizeEdgeChain] using
    (b62_foldl_bind_map (xs := c.terms)
      (f := fun term => b62NormalizeEdgeTerms term.2)
      (g := fun term image => (term.1 * image.1, image.2))
      (step := id) (init := 0)
      (coeff := fun acc image =>
        if image.2 = e then acc + image.1 else acc))

/-- Apply triangle normalization linearly to a finite B4 triangle chain. -/
def b62NormalizeTriangleChain
    (c : IntegerChain B62NormTriangle) : IntegerChain B62NormTriangle :=
  ⟨c.terms.bind fun term =>
    (b62NormalizeTriangleTerms term.2).map fun image =>
      (term.1 * image.1, image.2)⟩

/-- Coefficient expansion for triangle normalization over finite boundary lists. -/
theorem b62_normalize_triangleChain_coefficient
    (c : IntegerChain B62NormTriangle) (t : B62NormTriangle) :
    chainCoefficient (b62NormalizeTriangleChain c) t =
      c.terms.foldl (fun acc term =>
        (b62NormalizeTriangleTerms term.2).foldl
          (fun inner image =>
            if image.2 = t then inner + term.1 * image.1 else inner) acc) 0 := by
  simpa [chainCoefficient, b62NormalizeTriangleChain] using
    (b62_foldl_bind_map (xs := c.terms)
      (f := fun term => b62NormalizeTriangleTerms term.2)
      (g := fun term image => (term.1 * image.1, image.2))
      (step := id) (init := 0)
      (coeff := fun acc image =>
        if image.2 = t then acc + image.1 else acc))

private def b62TriangleUnit (t : B62NormTriangle) : IntegerChain B62NormTriangle :=
  ⟨[(1, t)]⟩

private def b62TetrahedronUnit (t : B62NormTetra) : IntegerChain B62NormTetra :=
  ⟨[(1, t)]⟩

/-- The two nondegenerate boundary edges cancel after normalization when the
first two triangle vertices coincide. -/
theorem b62_degenerate_triangle_boundary_aab
    (a c : B62NormVertex) (hac : a ≠ c) (e : B62NormEdge) :
    chainCoefficient
      (b62NormalizeEdgeChain
        (boundary2 (b62TriangleUnit (a, a, c)))) e = 0 := by
  rw [b62_normalize_edgeChain_coefficient]
  by_cases hlt : b62NormVertexCode a < b62NormVertexCode c
  · simp [b62TriangleUnit, boundary2, chainBoundary, triangleBoundaryGenerator,
      b62NormalizeEdgeTerms, hac, hlt]
    by_cases he : (a, c) = e <;> simp [he] <;> omega
  · have hgt : b62NormVertexCode c < b62NormVertexCode a := by
      have hne : b62NormVertexCode a ≠ b62NormVertexCode c := by
        intro heq
        exact hac (b62NormVertexCode_injective heq)
      omega
    simp [b62TriangleUnit, boundary2, chainBoundary, triangleBoundaryGenerator,
      b62NormalizeEdgeTerms, hac, hlt, hgt]
    by_cases he : (c, a) = e <;> simp [he] <;> omega

/-- The boundary of a triangle with its first and third vertices equal also
cancels coefficientwise after edge normalization. -/
theorem b62_degenerate_triangle_boundary_aba
    (a b : B62NormVertex) (hab : a ≠ b) (e : B62NormEdge) :
    chainCoefficient
      (b62NormalizeEdgeChain
        (boundary2 (b62TriangleUnit (a, b, a)))) e = 0 := by
  rw [b62_normalize_edgeChain_coefficient]
  by_cases hlt : b62NormVertexCode a < b62NormVertexCode b
  · have hnot : ¬ b62NormVertexCode b < b62NormVertexCode a := by omega
    have hba : b ≠ a := fun h => hab h.symm
    simp [b62TriangleUnit, boundary2, chainBoundary, triangleBoundaryGenerator,
      b62NormalizeEdgeTerms, hab, hba, hlt, hnot]
    by_cases he : (a, b) = e <;> simp [he, hba] <;> omega
  · have hgt : b62NormVertexCode b < b62NormVertexCode a := by
      have hne : b62NormVertexCode a ≠ b62NormVertexCode b := by
        intro heq
        exact hab (b62NormVertexCode_injective heq)
      omega
    have hnot : ¬ b62NormVertexCode a < b62NormVertexCode b := hlt
    have hba : b ≠ a := fun h => hab h.symm
    simp [b62TriangleUnit, boundary2, chainBoundary, triangleBoundaryGenerator,
      b62NormalizeEdgeTerms, hab, hba, hlt, hgt, hnot]
    by_cases he : (b, a) = e <;> simp [he, hba] <;> omega

/-- The boundary of a triangle with its last two vertices equal cancels after
normalizing its two copies of the same edge. -/
theorem b62_degenerate_triangle_boundary_abb
    (a b : B62NormVertex) (hab : a ≠ b) (e : B62NormEdge) :
    chainCoefficient
      (b62NormalizeEdgeChain
        (boundary2 (b62TriangleUnit (a, b, b)))) e = 0 := by
  rw [b62_normalize_edgeChain_coefficient]
  by_cases hlt : b62NormVertexCode a < b62NormVertexCode b
  · have hnot : ¬ b62NormVertexCode b < b62NormVertexCode a := by omega
    have hba : b ≠ a := fun h => hab h.symm
    simp [b62TriangleUnit, boundary2, chainBoundary, triangleBoundaryGenerator,
      b62NormalizeEdgeTerms, hab, hba, hlt, hnot]
    by_cases he : (a, b) = e <;> simp [he, hba] <;> omega
  · have hgt : b62NormVertexCode b < b62NormVertexCode a := by
      have hne : b62NormVertexCode a ≠ b62NormVertexCode b := by
        intro heq
        exact hab (b62NormVertexCode_injective heq)
      omega
    have hnot : ¬ b62NormVertexCode a < b62NormVertexCode b := hlt
    have hba : b ≠ a := fun h => hab h.symm
    simp [b62TriangleUnit, boundary2, chainBoundary, triangleBoundaryGenerator,
      b62NormalizeEdgeTerms, hab, hba, hlt, hgt, hnot]
    by_cases he : (b, a) = e <;> simp [he, hba] <;> omega

/-- Coefficientwise boundary descent for every repeated-vertex triangle. -/
theorem b62_degenerate_triangle_boundary
    (a b c : B62NormVertex) (hdeg : a = b ∨ a = c ∨ b = c)
    (e : B62NormEdge) :
    chainCoefficient
      (b62NormalizeEdgeChain
        (boundary2 (b62TriangleUnit (a, b, c)))) e =
    chainCoefficient
      (b62NormalizeEdgeChain
        (boundary2 (b62NormalizeTriangle (a, b, c)))) e := by
  rcases hdeg with hab | hac | hbc
  · subst b
    by_cases hac : a = c
    · subst c
      simp [b62TriangleUnit, b62NormalizeTriangle, b62NormalizeTriangleTerms,
        b62TriangleOrientation, b62NormalizeEdgeChain, boundary2, chainBoundary,
        triangleBoundaryGenerator, b62NormalizeEdgeTerms]
    · have hleft := b62_degenerate_triangle_boundary_aab a c hac e
      have hright : chainCoefficient
          (b62NormalizeEdgeChain
            (boundary2 (b62NormalizeTriangle (a, a, c)))) e = 0 := by
        simp [b62NormalizeTriangle, b62NormalizeTriangleTerms,
          b62TriangleOrientation, boundary2, chainBoundary,
          b62NormalizeEdgeChain, chainCoefficient]
      omega
  · subst c
    by_cases hab : a = b
    · subst b
      simp [b62TriangleUnit, b62NormalizeTriangle, b62NormalizeTriangleTerms,
        b62TriangleOrientation, b62NormalizeEdgeChain, boundary2, chainBoundary,
        triangleBoundaryGenerator, b62NormalizeEdgeTerms]
    · have hleft := b62_degenerate_triangle_boundary_aba a b hab e
      have hright : chainCoefficient
          (b62NormalizeEdgeChain
            (boundary2 (b62NormalizeTriangle (a, b, a)))) e = 0 := by
        simp [b62NormalizeTriangle, b62NormalizeTriangleTerms,
          b62TriangleOrientation, boundary2, chainBoundary,
          b62NormalizeEdgeChain, chainCoefficient]
      omega
  · subst c
    by_cases hab : a = b
    · subst b
      simp [b62TriangleUnit, b62NormalizeTriangle, b62NormalizeTriangleTerms,
        b62TriangleOrientation, b62NormalizeEdgeChain, boundary2, chainBoundary,
        triangleBoundaryGenerator, b62NormalizeEdgeTerms]
    · have hleft := b62_degenerate_triangle_boundary_abb a b hab e
      have hright : chainCoefficient
          (b62NormalizeEdgeChain
            (boundary2 (b62NormalizeTriangle (a, b, b)))) e = 0 := by
        simp [b62NormalizeTriangle, b62NormalizeTriangleTerms,
          b62TriangleOrientation, boundary2, chainBoundary,
          b62NormalizeEdgeChain, chainCoefficient]
      omega

/-- Boundary descent when the raw triangle is already in increasing order. -/
theorem b62_sorted_triangle_boundary_abc
    (a b c : B62NormVertex)
    (hab : b62NormVertexCode a < b62NormVertexCode b)
    (hbc : b62NormVertexCode b < b62NormVertexCode c)
    (e : B62NormEdge) :
    chainCoefficient
      (b62NormalizeEdgeChain
        (boundary2 (b62TriangleUnit (a, b, c)))) e =
    chainCoefficient
      (b62NormalizeEdgeChain
        (boundary2 (b62NormalizeTriangle (a, b, c)))) e := by
  have hac : b62NormVertexCode a < b62NormVertexCode c := by omega
  have habNe : a ≠ b := by
    intro h
    subst b
    omega
  have hacNe : a ≠ c := by
    intro h
    subst c
    omega
  have hbcNe : b ≠ c := by
    intro h
    subst c
    omega
  have habLe : b62NormVertexCode a ≤ b62NormVertexCode b := Nat.le_of_lt hab
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hbaNotLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode a := by omega
  have hcbNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have hcaNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  simp [b62TriangleUnit, b62NormalizeTriangle, b62NormalizeTriangleTerms,
    b62TriangleOrientation, b62SortTriangle, b62NormalizeEdgeChain,
    boundary2, chainBoundary, triangleBoundaryGenerator,
    b62NormalizeEdgeTerms, hab, hbc, hac, habLe, hbcLe, hacLe,
    hbaNotLe, hcbNotLe, hcaNotLe, habNe, hacNe, hbcNe]

/-- Boundary descent for the order a < c < b. -/
theorem b62_sorted_triangle_boundary_acb
    (a b c : B62NormVertex)
    (hac : b62NormVertexCode a < b62NormVertexCode c)
    (hcb : b62NormVertexCode c < b62NormVertexCode b)
    (e : B62NormEdge) :
    chainCoefficient
      (b62NormalizeEdgeChain
        (boundary2 (b62TriangleUnit (a, b, c)))) e =
    chainCoefficient
      (b62NormalizeEdgeChain
        (boundary2 (b62NormalizeTriangle (a, b, c)))) e := by
  have hab : b62NormVertexCode a < b62NormVertexCode b := by omega
  have hbc : ¬ b62NormVertexCode b < b62NormVertexCode c := by omega
  have habLe : b62NormVertexCode a ≤ b62NormVertexCode b := Nat.le_of_lt hab
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hcbLe : b62NormVertexCode c ≤ b62NormVertexCode b := Nat.le_of_lt hcb
  have hcaLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hbaLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode a := by omega
  have hbcLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode c := by omega
  have hcaNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  simp [b62TriangleUnit, b62NormalizeTriangle, b62NormalizeTriangleTerms,
    b62TriangleOrientation, b62SortTriangle, b62NormalizeEdgeChain,
    boundary2, chainBoundary, triangleBoundaryGenerator,
    b62NormalizeEdgeTerms, hab, hac, hbc, hcb, habNe, hacNe, hbcNe,
    habLe, hacLe, hcbLe, hcaLe, hbaLe, hbcLe, hcaNotLe]
  simp only [chainCoefficient]
  have hcbac : (c, b) ≠ (a, c) := by
    intro h
    cases h
    exact hacNe rfl
  have hcbab : (c, b) ≠ (a, b) := by
    intro h
    cases h
    exact hacNe rfl
  have hacab : (a, c) ≠ (a, b) := by
    intro h
    cases h
    exact hbcNe rfl
  by_cases he : (c, b) = e
  · subst e
    simp [chainCoefficient, b62NormalizeEdgeTerms, habNe, hacNe, hbcNe, hcbNe, List.map, List.foldl,
      hcbac, hcbab, hacab]
  · by_cases he' : (a, c) = e
    · subst e
      simp [chainCoefficient, b62NormalizeEdgeTerms, habNe, hacNe, hbcNe, hcbNe, List.map, List.foldl,
        hcbac, hcbab, hacab, he]
    · by_cases he'' : (a, b) = e
      · subst e
        simp [chainCoefficient, b62NormalizeEdgeTerms, habNe, hacNe, hbcNe, hcbNe, List.map, List.foldl,
          hcbac, hcbab, hacab, he, he']
      · simp [chainCoefficient, b62NormalizeEdgeTerms, habNe, hacNe, hbcNe, hcbNe, List.map, List.foldl,
          he, he', he'']

/-- Boundary descent for the order c < a < b. -/
theorem b62_sorted_triangle_boundary_cab
    (a b c : B62NormVertex)
    (hca : b62NormVertexCode c < b62NormVertexCode a)
    (hab : b62NormVertexCode a < b62NormVertexCode b)
    (e : B62NormEdge) :
    chainCoefficient
      (b62NormalizeEdgeChain
        (boundary2 (b62TriangleUnit (a, b, c)))) e =
    chainCoefficient
      (b62NormalizeEdgeChain
        (boundary2 (b62NormalizeTriangle (a, b, c)))) e := by
  have hcb : b62NormVertexCode c < b62NormVertexCode b := by omega
  have hac : ¬ b62NormVertexCode a < b62NormVertexCode c := by omega
  have hbcNot : ¬ b62NormVertexCode b < b62NormVertexCode c := by omega
  have hacLe : ¬ b62NormVertexCode a ≤ b62NormVertexCode c := by omega
  have hbaLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode a := by omega
  have hbcLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode c := by omega
  have hcaLe : b62NormVertexCode c ≤ b62NormVertexCode a := Nat.le_of_lt hca
  have hcbLe : b62NormVertexCode c ≤ b62NormVertexCode b := Nat.le_of_lt hcb
  have habLe : b62NormVertexCode a ≤ b62NormVertexCode b := Nat.le_of_lt hab
  have habNe : a ≠ b := by intro h; subst b; omega
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hcaNe : c ≠ a := fun h => hacNe h.symm
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  simp [b62TriangleUnit, b62NormalizeTriangle, b62NormalizeTriangleTerms,
    b62TriangleOrientation, b62SortTriangle, b62NormalizeEdgeChain,
    boundary2, chainBoundary, triangleBoundaryGenerator,
    b62NormalizeEdgeTerms, hca, hab, hcb, hac, hbcNot, hcaLe, hcbLe, habLe,
    hacLe, hbaLe, hbcLe, habNe, hacNe, hcaNe, hbcNe, hcbNe]
  simp only [chainCoefficient]
  have hcbac : (c, b) ≠ (a, c) := by intro h; cases h; exact hacNe rfl
  have hcbab : (c, b) ≠ (a, b) := by intro h; cases h; exact hacNe rfl
  have hacab : (a, c) ≠ (a, b) := by intro h; cases h; exact hbcNe rfl
  by_cases he : (c, b) = e
  · subst e
    simp [chainCoefficient, b62NormalizeEdgeTerms, habNe, hacNe, hbcNe,
      hcbNe, hcbac, hcbab, hacab, List.map, List.foldl]
  · by_cases he' : (a, c) = e
    · subst e
      simp [chainCoefficient, b62NormalizeEdgeTerms, habNe, hacNe, hbcNe,
        hcbNe, hcbac, hcbab, hacab, List.map, List.foldl, he]
    · by_cases he'' : (a, b) = e
      · subst e
        simp [chainCoefficient, b62NormalizeEdgeTerms, habNe, hacNe, hbcNe,
          hcbNe, hcbac, hcbab, hacab, List.map, List.foldl, he, he']
      · simp [chainCoefficient, b62NormalizeEdgeTerms, habNe, hacNe, hbcNe,
          hcbNe, he, he', he'', List.map, List.foldl]

/-- Boundary descent for the order b < a < c. -/
theorem b62_sorted_triangle_boundary_bac
    (a b c : B62NormVertex)
    (hba : b62NormVertexCode b < b62NormVertexCode a)
    (hac : b62NormVertexCode a < b62NormVertexCode c)
    (e : B62NormEdge) :
    chainCoefficient
      (b62NormalizeEdgeChain
        (boundary2 (b62TriangleUnit (a, b, c)))) e =
    chainCoefficient
      (b62NormalizeEdgeChain
        (boundary2 (b62NormalizeTriangle (a, b, c)))) e := by
  have hbc : b62NormVertexCode b < b62NormVertexCode c := by omega
  have habNot : ¬ b62NormVertexCode a < b62NormVertexCode b := by omega
  have hcaNot : ¬ b62NormVertexCode c < b62NormVertexCode a := by omega
  have hcbNot : ¬ b62NormVertexCode c < b62NormVertexCode b := by omega
  have hbaLe : b62NormVertexCode b ≤ b62NormVertexCode a := Nat.le_of_lt hba
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have habLe : ¬ b62NormVertexCode a ≤ b62NormVertexCode b := by omega
  have hcaLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  have hcbLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hbaNe : b ≠ a := fun h => habNe h.symm
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hcaNe : c ≠ a := fun h => hacNe h.symm
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  simp [b62TriangleUnit, b62NormalizeTriangle, b62NormalizeTriangleTerms,
    b62TriangleOrientation, b62SortTriangle, b62NormalizeEdgeChain,
    boundary2, chainBoundary, triangleBoundaryGenerator,
    b62NormalizeEdgeTerms, hba, hac, hbc, habNot, hcaNot, hcbNot,
    hbaLe, hacLe, hbcLe, habLe, hcaLe, hcbLe, habNe, hbaNe, hacNe,
    hcaNe, hbcNe, hcbNe]
  simp only [chainCoefficient]
  have hbcac : (b, c) ≠ (a, c) := by intro h; cases h; exact habNe rfl
  have hbcba : (b, c) ≠ (b, a) := by intro h; cases h; exact hacNe rfl
  have hacba : (a, c) ≠ (b, a) := by intro h; cases h; exact habNe rfl
  by_cases he : (b, c) = e
  · subst e
    simp [chainCoefficient, b62NormalizeEdgeTerms, habNe, hbaNe, hacNe,
      hcaNe, hbcNe, hcbNe, hbcac, hbcba, hacba, List.map, List.foldl]
  · by_cases he' : (a, c) = e
    · subst e
      simp [chainCoefficient, b62NormalizeEdgeTerms, habNe, hbaNe, hacNe,
        hcaNe, hbcNe, hcbNe, hbcac, hbcba, hacba, List.map, List.foldl, he]
    · by_cases he'' : (b, a) = e
      · subst e
        simp [chainCoefficient, b62NormalizeEdgeTerms, habNe, hbaNe, hacNe,
          hcaNe, hbcNe, hcbNe, hbcac, hbcba, hacba, List.map, List.foldl, he, he']
      · simp [chainCoefficient, b62NormalizeEdgeTerms, habNe, hbaNe, hacNe,
          hcaNe, hbcNe, hcbNe, he, he', he'', List.map, List.foldl]

/-- Boundary descent for the order b < c < a. -/
theorem b62_sorted_triangle_boundary_bca
    (a b c : B62NormVertex)
    (hbc : b62NormVertexCode b < b62NormVertexCode c)
    (hca : b62NormVertexCode c < b62NormVertexCode a)
    (e : B62NormEdge) :
    chainCoefficient
      (b62NormalizeEdgeChain
        (boundary2 (b62TriangleUnit (a, b, c)))) e =
    chainCoefficient
      (b62NormalizeEdgeChain
        (boundary2 (b62NormalizeTriangle (a, b, c)))) e := by
  have hba : b62NormVertexCode b < b62NormVertexCode a := by omega
  have habNot : ¬ b62NormVertexCode a < b62NormVertexCode b := by omega
  have hacNot : ¬ b62NormVertexCode a < b62NormVertexCode c := by omega
  have hcbNot : ¬ b62NormVertexCode c < b62NormVertexCode b := by omega
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have hcaLe : b62NormVertexCode c ≤ b62NormVertexCode a := Nat.le_of_lt hca
  have hbaLe : b62NormVertexCode b ≤ b62NormVertexCode a := Nat.le_of_lt hba
  have habLe : ¬ b62NormVertexCode a ≤ b62NormVertexCode b := by omega
  have hacLe : ¬ b62NormVertexCode a ≤ b62NormVertexCode c := by omega
  have hcbLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hbaNe : b ≠ a := fun h => habNe h.symm
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hcaNe : c ≠ a := fun h => hacNe h.symm
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  simp [b62TriangleUnit, b62NormalizeTriangle, b62NormalizeTriangleTerms,
    b62TriangleOrientation, b62SortTriangle, b62NormalizeEdgeChain,
    boundary2, chainBoundary, triangleBoundaryGenerator,
    b62NormalizeEdgeTerms, hbc, hca, hba, habNot, hacNot, hcbNot,
    hbcLe, hcaLe, hbaLe, habLe, hacLe, hcbLe, habNe, hbaNe, hacNe,
    hcaNe, hbcNe, hcbNe]
  simp only [chainCoefficient]
  have hbcca : (b, c) ≠ (c, a) := by intro h; cases h; exact hbcNe rfl
  have hbcbA : (b, c) ≠ (b, a) := by intro h; cases h; exact hcaNe rfl
  have hcaba : (c, a) ≠ (b, a) := by intro h; cases h; exact hcbNe rfl
  by_cases he : (b, c) = e
  · subst e
    simp [chainCoefficient, b62NormalizeEdgeTerms, habNe, hbaNe, hacNe,
      hcaNe, hbcNe, hcbNe, hbcca, hbcbA, hcaba, List.map, List.foldl]
  · by_cases he' : (c, a) = e
    · subst e
      simp [chainCoefficient, b62NormalizeEdgeTerms, habNe, hbaNe, hacNe,
        hcaNe, hbcNe, hcbNe, hbcca, hbcbA, hcaba, List.map, List.foldl, he]
    · by_cases he'' : (b, a) = e
      · subst e
        simp [chainCoefficient, b62NormalizeEdgeTerms, habNe, hbaNe, hacNe,
          hcaNe, hbcNe, hcbNe, hbcca, hbcbA, hcaba, List.map, List.foldl, he, he']
      · simp [chainCoefficient, b62NormalizeEdgeTerms, habNe, hbaNe, hacNe,
          hcaNe, hbcNe, hcbNe, he, he', he'', List.map, List.foldl]

/-- Boundary descent for the order c < b < a. -/
theorem b62_sorted_triangle_boundary_cba
    (a b c : B62NormVertex)
    (hcb : b62NormVertexCode c < b62NormVertexCode b)
    (hba : b62NormVertexCode b < b62NormVertexCode a)
    (e : B62NormEdge) :
    chainCoefficient
      (b62NormalizeEdgeChain
        (boundary2 (b62TriangleUnit (a, b, c)))) e =
    chainCoefficient
      (b62NormalizeEdgeChain
        (boundary2 (b62NormalizeTriangle (a, b, c)))) e := by
  have hca : b62NormVertexCode c < b62NormVertexCode a := by omega
  have habNot : ¬ b62NormVertexCode a < b62NormVertexCode b := by omega
  have hacNot : ¬ b62NormVertexCode a < b62NormVertexCode c := by omega
  have hbcNot : ¬ b62NormVertexCode b < b62NormVertexCode c := by omega
  have hcbLe : b62NormVertexCode c ≤ b62NormVertexCode b := Nat.le_of_lt hcb
  have hbaLe : b62NormVertexCode b ≤ b62NormVertexCode a := Nat.le_of_lt hba
  have hcaLe : b62NormVertexCode c ≤ b62NormVertexCode a := Nat.le_of_lt hca
  have habLe : ¬ b62NormVertexCode a ≤ b62NormVertexCode b := by omega
  have hacLe : ¬ b62NormVertexCode a ≤ b62NormVertexCode c := by omega
  have hbcLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode c := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hbaNe : b ≠ a := fun h => habNe h.symm
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hcaNe : c ≠ a := fun h => hacNe h.symm
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  simp [b62TriangleUnit, b62NormalizeTriangle, b62NormalizeTriangleTerms,
    b62TriangleOrientation, b62SortTriangle, b62NormalizeEdgeChain,
    boundary2, chainBoundary, triangleBoundaryGenerator,
    b62NormalizeEdgeTerms, hcb, hba, hca, habNot, hacNot, hbcNot,
    hcbLe, hbaLe, hcaLe, habLe, hacLe, hbcLe, habNe, hbaNe, hacNe,
    hcaNe, hbcNe, hcbNe]
  simp only [chainCoefficient]
  have hcbca : (c, b) ≠ (c, a) := by intro h; cases h; exact habNe rfl
  have hcbba : (c, b) ≠ (b, a) := by intro h; cases h; exact hcbNe rfl
  have hcaba : (c, a) ≠ (b, a) := by intro h; cases h; exact hcbNe rfl
  by_cases he : (c, b) = e
  · subst e
    simp [chainCoefficient, b62NormalizeEdgeTerms, habNe, hbaNe, hacNe,
      hcaNe, hbcNe, hcbNe, hcbca, hcbba, hcaba, List.map, List.foldl]
  · by_cases he' : (c, a) = e
    · subst e
      simp [chainCoefficient, b62NormalizeEdgeTerms, habNe, hbaNe, hacNe,
        hcaNe, hbcNe, hcbNe, hcbca, hcbba, hcaba, List.map, List.foldl, he]
    · by_cases he'' : (b, a) = e
      · subst e
        simp [chainCoefficient, b62NormalizeEdgeTerms, habNe, hbaNe, hacNe,
          hcaNe, hbcNe, hcbNe, hcbca, hcbba, hcaba, List.map, List.foldl, he, he']
      · simp [chainCoefficient, b62NormalizeEdgeTerms, habNe, hbaNe, hacNe,
          hcaNe, hbcNe, hcbNe, he, he', he'', List.map, List.foldl]

/-- Edge normalization preserves the exact B4 boundary coefficient at every
vertex. This is the degree-1 boundary-descent theorem. -/
theorem b62_normalize_edge_boundary (e : B62NormEdge) (x : B62NormVertex) :
    chainCoefficient (boundary1 (b62NormalizeEdge e)) x =
      chainCoefficient (boundary1 (b62EdgeUnit e)) x := by
  rcases e with ⟨a, b⟩
  by_cases hdeg : a = b
  · subst b
    by_cases hax : a = x <;>
      simp [b62NormalizeEdge, b62EdgeUnit, boundary1, chainBoundary,
        b62NormalizeEdgeTerms, edgeBoundaryGenerator, chainCoefficient, hax] <;> omega
  · by_cases hlt : b62NormVertexCode a < b62NormVertexCode b
    · simp [b62NormalizeEdge, hdeg, hlt, b62EdgeUnit, boundary1,
        chainBoundary, b62NormalizeEdgeTerms, edgeBoundaryGenerator, chainCoefficient, List.foldl, List.bind, List.map] <;> omega
    · have hgt : b62NormVertexCode b < b62NormVertexCode a := by
        have hne : b62NormVertexCode a ≠ b62NormVertexCode b := by
          intro heq
          have : a = b := b62NormVertexCode_injective heq
          exact hdeg this
        omega
      simp [b62NormalizeEdge, hdeg, hlt, hgt, b62EdgeUnit, boundary1,
        chainBoundary, b62NormalizeEdgeTerms, edgeBoundaryGenerator, chainCoefficient, List.foldl, List.bind, List.map]
      by_cases hax : a = x <;> by_cases hbx : b = x <;> simp_all

private theorem b62_code_lt_reverse_of_ne
    (x y : B62NormVertex) (hne : x ≠ y)
    (hlt : ¬ b62NormVertexCode x < b62NormVertexCode y) :
    b62NormVertexCode y < b62NormVertexCode x := by
  have hcode : b62NormVertexCode x ≠ b62NormVertexCode y := by
    intro heq
    exact hne (b62NormVertexCode_injective heq)
  omega

/-- Coefficientwise boundary descent for every ordered triangle tuple. -/
theorem b62_normalize_triangle_boundary
    (a b c : B62NormVertex) (e : B62NormEdge) :
    chainCoefficient
      (b62NormalizeEdgeChain
        (boundary2 (b62TriangleUnit (a, b, c)))) e =
    chainCoefficient
      (b62NormalizeEdgeChain
        (boundary2 (b62NormalizeTriangle (a, b, c)))) e := by
  by_cases hab : a = b
  · exact b62_degenerate_triangle_boundary a b c (Or.inl hab) e
  · by_cases hac : a = c
    · exact b62_degenerate_triangle_boundary a b c (Or.inr (Or.inl hac)) e
    · by_cases hbc : b = c
      · exact b62_degenerate_triangle_boundary a b c (Or.inr (Or.inr hbc)) e
      · have habCode : b62NormVertexCode a ≠ b62NormVertexCode b := by
          intro h
          exact hab (b62NormVertexCode_injective h)
        have hacCode : b62NormVertexCode a ≠ b62NormVertexCode c := by
          intro h
          exact hac (b62NormVertexCode_injective h)
        have hbcCode : b62NormVertexCode b ≠ b62NormVertexCode c := by
          intro h
          exact hbc (b62NormVertexCode_injective h)
        by_cases habLt : b62NormVertexCode a < b62NormVertexCode b
        · by_cases hbcLt : b62NormVertexCode b < b62NormVertexCode c
          · exact b62_sorted_triangle_boundary_abc a b c habLt hbcLt e
          · have hcbLt : b62NormVertexCode c < b62NormVertexCode b := by
              have hne : b62NormVertexCode b ≠ b62NormVertexCode c := hbcCode
              omega
            by_cases hacLt : b62NormVertexCode a < b62NormVertexCode c
            · exact b62_sorted_triangle_boundary_acb a b c hacLt hcbLt e
            · have hcaLt : b62NormVertexCode c < b62NormVertexCode a := by
                have hne : b62NormVertexCode a ≠ b62NormVertexCode c := hacCode
                omega
              exact b62_sorted_triangle_boundary_cab a b c hcaLt habLt e
        · have hbaLt : b62NormVertexCode b < b62NormVertexCode a := by
            have hne : b62NormVertexCode a ≠ b62NormVertexCode b := habCode
            omega
          by_cases hacLt : b62NormVertexCode a < b62NormVertexCode c
          · exact b62_sorted_triangle_boundary_bac a b c hbaLt hacLt e
          · have hcaLt : b62NormVertexCode c < b62NormVertexCode a := by
              have hne : b62NormVertexCode a ≠ b62NormVertexCode c := hacCode
              omega
            by_cases hbcLt : b62NormVertexCode b < b62NormVertexCode c
            · exact b62_sorted_triangle_boundary_bca a b c hbcLt hcaLt e
            · have hcbLt : b62NormVertexCode c < b62NormVertexCode b := by
                have hne : b62NormVertexCode b ≠ b62NormVertexCode c := hbcCode
                omega
              exact b62_sorted_triangle_boundary_cba a b c hcbLt hbaLt e

/-- Stable proposition name for the degree-2 boundary-descent contract. -/
def b62_normalize_triangle_boundary_obligation : Prop :=
  ∀ (t : B62NormTriangle) (e : B62NormEdge),
    chainCoefficient
      (b62NormalizeEdgeChain (boundary2 (b62TriangleUnit t))) e =
    chainCoefficient
      (b62NormalizeEdgeChain (boundary2 (b62NormalizeTriangle t))) e

/-- The retained contract proposition is discharged by the general theorem. -/
theorem b62_normalize_triangle_boundary_obligation_holds :
    b62_normalize_triangle_boundary_obligation := by
  intro t e
  rcases t with ⟨a, b, c⟩
  exact b62_normalize_triangle_boundary a b c e

/-- Boundary descent for raw order ABDC under the sorted A<B<C<D code order. -/
theorem b62_tetra_boundary_order_abdc
    (a b c d : B62NormVertex)
    (hab : b62NormVertexCode a < b62NormVertexCode b)
    (hbc : b62NormVertexCode b < b62NormVertexCode c)
    (hcd : b62NormVertexCode c < b62NormVertexCode d)
    (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain
        (boundary3 (b62TetrahedronUnit (a, b, d, c)))) face =
    chainCoefficient
      (b62NormalizeTriangleChain
        (boundary3 (b62NormalizeTetrahedron (a, b, d, c)))) face := by
  have hac : b62NormVertexCode a < b62NormVertexCode c := by omega
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hcaNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  have had : b62NormVertexCode a < b62NormVertexCode d := by omega
  have hadLe : b62NormVertexCode a ≤ b62NormVertexCode d := Nat.le_of_lt had
  have hdaNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode a := by omega
  have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
  have hbdLe : b62NormVertexCode b ≤ b62NormVertexCode d := Nat.le_of_lt hbd
  have hdbNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode b := by omega
  have habLe : b62NormVertexCode a ≤ b62NormVertexCode b := Nat.le_of_lt hab
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have hcdLe : b62NormVertexCode c ≤ b62NormVertexCode d := Nat.le_of_lt hcd
  have hbaNotLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode a := by omega
  have hcbNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have hdcNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode c := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hbaNe : b ≠ a := fun h => habNe h.symm
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hcaNe : c ≠ a := fun h => hacNe h.symm
  have hadNe : a ≠ d := by intro h; subst d; omega
  have hdaNe : d ≠ a := fun h => hadNe h.symm
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  have hbdNe : b ≠ d := by intro h; subst d; omega
  have hdbNe : d ≠ b := fun h => hbdNe h.symm
  have hcdNe : c ≠ d := by intro h; subst d; omega
  have hdcNe : d ≠ c := fun h => hcdNe h.symm
  simp [b62TetrahedronUnit, b62NormalizeTetrahedron, b62NormalizeTetrahedronTerms,
    b62TetrahedronOrientation, b62TetrahedronSortSign, b62SortTetrahedron,
    b62CompareSwapVertices, b62NormalizeTriangleChain, b62NormalizeTriangleTerms,
    b62TriangleOrientation, b62SortTriangle, boundary3, chainBoundary,
    tetraBoundaryGenerator, hab, hbc, hcd, hab, hac, had, hbc, hbd, hcd,
    hbaNotLe, hcaNotLe, hdaNotLe, hcbNotLe, hdbNotLe, hdcNotLe,
    habLe, hbcLe, hcdLe, hacLe, hbdLe, hadLe,
    habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe,
    hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
  all_goals
    simp only [chainCoefficient]
    by_cases hf1 : (b, c, d) = face
    · subst face
      simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
    · by_cases hf2 : (a, c, d) = face
      · subst face
        simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe,
          hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1]
      · by_cases hf3 : (a, b, d) = face
        · subst face
          simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe,
            hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2]
        · by_cases hf4 : (a, b, c) = face
          · subst face
            simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe,
              hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3]
          · simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe,
              hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3, hf4]



/-- Boundary descent for raw order ACBD under its strict code order. -/
theorem b62_tetra_boundary_order_acbd
    (a b c d : B62NormVertex)
    (hab : b62NormVertexCode a < b62NormVertexCode b)
    (hbc : b62NormVertexCode b < b62NormVertexCode c)
    (hcd : b62NormVertexCode c < b62NormVertexCode d)
    (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62TetrahedronUnit (a, c, b, d)))) face =
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62NormalizeTetrahedron (a, c, b, d)))) face := by
  have hac : b62NormVertexCode a < b62NormVertexCode c := by omega
  have had : b62NormVertexCode a < b62NormVertexCode d := by omega
  have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
  have habLe : b62NormVertexCode a ≤ b62NormVertexCode b := Nat.le_of_lt hab
  have hbaNotLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode a := by omega
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hcaNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  have hadLe : b62NormVertexCode a ≤ b62NormVertexCode d := Nat.le_of_lt had
  have hdaNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode a := by omega
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have hcbNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have hbdLe : b62NormVertexCode b ≤ b62NormVertexCode d := Nat.le_of_lt hbd
  have hdbNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode b := by omega
  have hcdLe : b62NormVertexCode c ≤ b62NormVertexCode d := Nat.le_of_lt hcd
  have hdcNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode c := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hbaNe : b ≠ a := fun h => habNe h.symm
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hcaNe : c ≠ a := fun h => hacNe h.symm
  have hadNe : a ≠ d := by intro h; subst d; omega
  have hdaNe : d ≠ a := fun h => hadNe h.symm
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  have hbdNe : b ≠ d := by intro h; subst d; omega
  have hdbNe : d ≠ b := fun h => hbdNe h.symm
  have hcdNe : c ≠ d := by intro h; subst d; omega
  have hdcNe : d ≠ c := fun h => hcdNe h.symm
  simp [b62TetrahedronUnit, b62NormalizeTetrahedron, b62NormalizeTetrahedronTerms, b62TetrahedronOrientation, b62TetrahedronSortSign, b62SortTetrahedron, b62CompareSwapVertices, b62NormalizeTriangleChain, b62NormalizeTriangleTerms, b62TriangleOrientation, b62SortTriangle, boundary3, chainBoundary, tetraBoundaryGenerator, hab, hbc, hcd, hab, hac, had, hbc, hbd, hcd, hbaNotLe, hcaNotLe, hdaNotLe, hcbNotLe, hdbNotLe, hdcNotLe, habLe, hacLe, hadLe, hbcLe, hbdLe, hcdLe, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
  all_goals
    simp only [chainCoefficient]
    by_cases hf1 : (b, c, d) = face
    · subst face
      simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
    · by_cases hf2 : (a, c, d) = face
      · subst face
        simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1]
      · by_cases hf3 : (a, b, d) = face
        · subst face
          simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2]
        · by_cases hf4 : (a, b, c) = face
          · subst face
            simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3]
          · simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3, hf4]


/-- Boundary descent for raw order ACDB under its strict code order. -/
theorem b62_tetra_boundary_order_acdb
    (a b c d : B62NormVertex)
    (hab : b62NormVertexCode a < b62NormVertexCode b)
    (hbc : b62NormVertexCode b < b62NormVertexCode c)
    (hcd : b62NormVertexCode c < b62NormVertexCode d)
    (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62TetrahedronUnit (a, c, d, b)))) face =
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62NormalizeTetrahedron (a, c, d, b)))) face := by
  have hac : b62NormVertexCode a < b62NormVertexCode c := by omega
  have had : b62NormVertexCode a < b62NormVertexCode d := by omega
  have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
  have habLe : b62NormVertexCode a ≤ b62NormVertexCode b := Nat.le_of_lt hab
  have hbaNotLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode a := by omega
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hcaNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  have hadLe : b62NormVertexCode a ≤ b62NormVertexCode d := Nat.le_of_lt had
  have hdaNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode a := by omega
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have hcbNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have hbdLe : b62NormVertexCode b ≤ b62NormVertexCode d := Nat.le_of_lt hbd
  have hdbNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode b := by omega
  have hcdLe : b62NormVertexCode c ≤ b62NormVertexCode d := Nat.le_of_lt hcd
  have hdcNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode c := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hbaNe : b ≠ a := fun h => habNe h.symm
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hcaNe : c ≠ a := fun h => hacNe h.symm
  have hadNe : a ≠ d := by intro h; subst d; omega
  have hdaNe : d ≠ a := fun h => hadNe h.symm
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  have hbdNe : b ≠ d := by intro h; subst d; omega
  have hdbNe : d ≠ b := fun h => hbdNe h.symm
  have hcdNe : c ≠ d := by intro h; subst d; omega
  have hdcNe : d ≠ c := fun h => hcdNe h.symm
  simp [b62TetrahedronUnit, b62NormalizeTetrahedron, b62NormalizeTetrahedronTerms, b62TetrahedronOrientation, b62TetrahedronSortSign, b62SortTetrahedron, b62CompareSwapVertices, b62NormalizeTriangleChain, b62NormalizeTriangleTerms, b62TriangleOrientation, b62SortTriangle, boundary3, chainBoundary, tetraBoundaryGenerator, hab, hbc, hcd, hab, hac, had, hbc, hbd, hcd, hbaNotLe, hcaNotLe, hdaNotLe, hcbNotLe, hdbNotLe, hdcNotLe, habLe, hacLe, hadLe, hbcLe, hbdLe, hcdLe, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
  all_goals
    simp only [chainCoefficient]
    by_cases hf1 : (b, c, d) = face
    · subst face
      simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
    · by_cases hf2 : (a, c, d) = face
      · subst face
        simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1]
      · by_cases hf3 : (a, b, d) = face
        · subst face
          simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2]
        · by_cases hf4 : (a, b, c) = face
          · subst face
            simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3]
          · simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3, hf4]


/-- Boundary descent for raw order ADBC under its strict code order. -/
theorem b62_tetra_boundary_order_adbc
    (a b c d : B62NormVertex)
    (hab : b62NormVertexCode a < b62NormVertexCode b)
    (hbc : b62NormVertexCode b < b62NormVertexCode c)
    (hcd : b62NormVertexCode c < b62NormVertexCode d)
    (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62TetrahedronUnit (a, d, b, c)))) face =
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62NormalizeTetrahedron (a, d, b, c)))) face := by
  have hac : b62NormVertexCode a < b62NormVertexCode c := by omega
  have had : b62NormVertexCode a < b62NormVertexCode d := by omega
  have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
  have habLe : b62NormVertexCode a ≤ b62NormVertexCode b := Nat.le_of_lt hab
  have hbaNotLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode a := by omega
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hcaNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  have hadLe : b62NormVertexCode a ≤ b62NormVertexCode d := Nat.le_of_lt had
  have hdaNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode a := by omega
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have hcbNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have hbdLe : b62NormVertexCode b ≤ b62NormVertexCode d := Nat.le_of_lt hbd
  have hdbNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode b := by omega
  have hcdLe : b62NormVertexCode c ≤ b62NormVertexCode d := Nat.le_of_lt hcd
  have hdcNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode c := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hbaNe : b ≠ a := fun h => habNe h.symm
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hcaNe : c ≠ a := fun h => hacNe h.symm
  have hadNe : a ≠ d := by intro h; subst d; omega
  have hdaNe : d ≠ a := fun h => hadNe h.symm
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  have hbdNe : b ≠ d := by intro h; subst d; omega
  have hdbNe : d ≠ b := fun h => hbdNe h.symm
  have hcdNe : c ≠ d := by intro h; subst d; omega
  have hdcNe : d ≠ c := fun h => hcdNe h.symm
  simp [b62TetrahedronUnit, b62NormalizeTetrahedron, b62NormalizeTetrahedronTerms, b62TetrahedronOrientation, b62TetrahedronSortSign, b62SortTetrahedron, b62CompareSwapVertices, b62NormalizeTriangleChain, b62NormalizeTriangleTerms, b62TriangleOrientation, b62SortTriangle, boundary3, chainBoundary, tetraBoundaryGenerator, hab, hbc, hcd, hab, hac, had, hbc, hbd, hcd, hbaNotLe, hcaNotLe, hdaNotLe, hcbNotLe, hdbNotLe, hdcNotLe, habLe, hacLe, hadLe, hbcLe, hbdLe, hcdLe, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
  all_goals
    simp only [chainCoefficient]
    by_cases hf1 : (b, c, d) = face
    · subst face
      simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
    · by_cases hf2 : (a, c, d) = face
      · subst face
        simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1]
      · by_cases hf3 : (a, b, d) = face
        · subst face
          simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2]
        · by_cases hf4 : (a, b, c) = face
          · subst face
            simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3]
          · simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3, hf4]


/-- Boundary descent for raw order ADCB under its strict code order. -/
theorem b62_tetra_boundary_order_adcb
    (a b c d : B62NormVertex)
    (hab : b62NormVertexCode a < b62NormVertexCode b)
    (hbc : b62NormVertexCode b < b62NormVertexCode c)
    (hcd : b62NormVertexCode c < b62NormVertexCode d)
    (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62TetrahedronUnit (a, d, c, b)))) face =
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62NormalizeTetrahedron (a, d, c, b)))) face := by
  have hac : b62NormVertexCode a < b62NormVertexCode c := by omega
  have had : b62NormVertexCode a < b62NormVertexCode d := by omega
  have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
  have habLe : b62NormVertexCode a ≤ b62NormVertexCode b := Nat.le_of_lt hab
  have hbaNotLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode a := by omega
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hcaNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  have hadLe : b62NormVertexCode a ≤ b62NormVertexCode d := Nat.le_of_lt had
  have hdaNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode a := by omega
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have hcbNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have hbdLe : b62NormVertexCode b ≤ b62NormVertexCode d := Nat.le_of_lt hbd
  have hdbNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode b := by omega
  have hcdLe : b62NormVertexCode c ≤ b62NormVertexCode d := Nat.le_of_lt hcd
  have hdcNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode c := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hbaNe : b ≠ a := fun h => habNe h.symm
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hcaNe : c ≠ a := fun h => hacNe h.symm
  have hadNe : a ≠ d := by intro h; subst d; omega
  have hdaNe : d ≠ a := fun h => hadNe h.symm
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  have hbdNe : b ≠ d := by intro h; subst d; omega
  have hdbNe : d ≠ b := fun h => hbdNe h.symm
  have hcdNe : c ≠ d := by intro h; subst d; omega
  have hdcNe : d ≠ c := fun h => hcdNe h.symm
  simp [b62TetrahedronUnit, b62NormalizeTetrahedron, b62NormalizeTetrahedronTerms, b62TetrahedronOrientation, b62TetrahedronSortSign, b62SortTetrahedron, b62CompareSwapVertices, b62NormalizeTriangleChain, b62NormalizeTriangleTerms, b62TriangleOrientation, b62SortTriangle, boundary3, chainBoundary, tetraBoundaryGenerator, hab, hbc, hcd, hab, hac, had, hbc, hbd, hcd, hbaNotLe, hcaNotLe, hdaNotLe, hcbNotLe, hdbNotLe, hdcNotLe, habLe, hacLe, hadLe, hbcLe, hbdLe, hcdLe, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
  all_goals
    simp only [chainCoefficient]
    by_cases hf1 : (b, c, d) = face
    · subst face
      simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
    · by_cases hf2 : (a, c, d) = face
      · subst face
        simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1]
      · by_cases hf3 : (a, b, d) = face
        · subst face
          simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2]
        · by_cases hf4 : (a, b, c) = face
          · subst face
            simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3]
          · simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3, hf4]


/-- Boundary descent for raw order BADC under its strict code order. -/
theorem b62_tetra_boundary_order_badc
    (a b c d : B62NormVertex)
    (hab : b62NormVertexCode a < b62NormVertexCode b)
    (hbc : b62NormVertexCode b < b62NormVertexCode c)
    (hcd : b62NormVertexCode c < b62NormVertexCode d)
    (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62TetrahedronUnit (b, a, d, c)))) face =
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62NormalizeTetrahedron (b, a, d, c)))) face := by
  have hac : b62NormVertexCode a < b62NormVertexCode c := by omega
  have had : b62NormVertexCode a < b62NormVertexCode d := by omega
  have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
  have habLe : b62NormVertexCode a ≤ b62NormVertexCode b := Nat.le_of_lt hab
  have hbaNotLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode a := by omega
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hcaNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  have hadLe : b62NormVertexCode a ≤ b62NormVertexCode d := Nat.le_of_lt had
  have hdaNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode a := by omega
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have hcbNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have hbdLe : b62NormVertexCode b ≤ b62NormVertexCode d := Nat.le_of_lt hbd
  have hdbNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode b := by omega
  have hcdLe : b62NormVertexCode c ≤ b62NormVertexCode d := Nat.le_of_lt hcd
  have hdcNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode c := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hbaNe : b ≠ a := fun h => habNe h.symm
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hcaNe : c ≠ a := fun h => hacNe h.symm
  have hadNe : a ≠ d := by intro h; subst d; omega
  have hdaNe : d ≠ a := fun h => hadNe h.symm
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  have hbdNe : b ≠ d := by intro h; subst d; omega
  have hdbNe : d ≠ b := fun h => hbdNe h.symm
  have hcdNe : c ≠ d := by intro h; subst d; omega
  have hdcNe : d ≠ c := fun h => hcdNe h.symm
  simp [b62TetrahedronUnit, b62NormalizeTetrahedron, b62NormalizeTetrahedronTerms, b62TetrahedronOrientation, b62TetrahedronSortSign, b62SortTetrahedron, b62CompareSwapVertices, b62NormalizeTriangleChain, b62NormalizeTriangleTerms, b62TriangleOrientation, b62SortTriangle, boundary3, chainBoundary, tetraBoundaryGenerator, hab, hbc, hcd, hab, hac, had, hbc, hbd, hcd, hbaNotLe, hcaNotLe, hdaNotLe, hcbNotLe, hdbNotLe, hdcNotLe, habLe, hacLe, hadLe, hbcLe, hbdLe, hcdLe, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
  all_goals
    simp only [chainCoefficient]
    by_cases hf1 : (b, c, d) = face
    · subst face
      simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
    · by_cases hf2 : (a, c, d) = face
      · subst face
        simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1]
      · by_cases hf3 : (a, b, d) = face
        · subst face
          simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2]
        · by_cases hf4 : (a, b, c) = face
          · subst face
            simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3]
          · simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3, hf4]


/-- Boundary descent for raw order BCAD under its strict code order. -/
theorem b62_tetra_boundary_order_bcad
    (a b c d : B62NormVertex)
    (hab : b62NormVertexCode a < b62NormVertexCode b)
    (hbc : b62NormVertexCode b < b62NormVertexCode c)
    (hcd : b62NormVertexCode c < b62NormVertexCode d)
    (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62TetrahedronUnit (b, c, a, d)))) face =
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62NormalizeTetrahedron (b, c, a, d)))) face := by
  have hac : b62NormVertexCode a < b62NormVertexCode c := by omega
  have had : b62NormVertexCode a < b62NormVertexCode d := by omega
  have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
  have habLe : b62NormVertexCode a ≤ b62NormVertexCode b := Nat.le_of_lt hab
  have hbaNotLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode a := by omega
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hcaNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  have hadLe : b62NormVertexCode a ≤ b62NormVertexCode d := Nat.le_of_lt had
  have hdaNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode a := by omega
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have hcbNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have hbdLe : b62NormVertexCode b ≤ b62NormVertexCode d := Nat.le_of_lt hbd
  have hdbNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode b := by omega
  have hcdLe : b62NormVertexCode c ≤ b62NormVertexCode d := Nat.le_of_lt hcd
  have hdcNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode c := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hbaNe : b ≠ a := fun h => habNe h.symm
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hcaNe : c ≠ a := fun h => hacNe h.symm
  have hadNe : a ≠ d := by intro h; subst d; omega
  have hdaNe : d ≠ a := fun h => hadNe h.symm
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  have hbdNe : b ≠ d := by intro h; subst d; omega
  have hdbNe : d ≠ b := fun h => hbdNe h.symm
  have hcdNe : c ≠ d := by intro h; subst d; omega
  have hdcNe : d ≠ c := fun h => hcdNe h.symm
  simp [b62TetrahedronUnit, b62NormalizeTetrahedron, b62NormalizeTetrahedronTerms, b62TetrahedronOrientation, b62TetrahedronSortSign, b62SortTetrahedron, b62CompareSwapVertices, b62NormalizeTriangleChain, b62NormalizeTriangleTerms, b62TriangleOrientation, b62SortTriangle, boundary3, chainBoundary, tetraBoundaryGenerator, hab, hbc, hcd, hab, hac, had, hbc, hbd, hcd, hbaNotLe, hcaNotLe, hdaNotLe, hcbNotLe, hdbNotLe, hdcNotLe, habLe, hacLe, hadLe, hbcLe, hbdLe, hcdLe, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
  all_goals
    simp only [chainCoefficient]
    by_cases hf1 : (b, c, d) = face
    · subst face
      simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
    · by_cases hf2 : (a, c, d) = face
      · subst face
        simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1]
      · by_cases hf3 : (a, b, d) = face
        · subst face
          simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2]
        · by_cases hf4 : (a, b, c) = face
          · subst face
            simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3]
          · simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3, hf4]


/-- Boundary descent for raw order BCDA under its strict code order. -/
theorem b62_tetra_boundary_order_bcda
    (a b c d : B62NormVertex)
    (hab : b62NormVertexCode a < b62NormVertexCode b)
    (hbc : b62NormVertexCode b < b62NormVertexCode c)
    (hcd : b62NormVertexCode c < b62NormVertexCode d)
    (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62TetrahedronUnit (b, c, d, a)))) face =
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62NormalizeTetrahedron (b, c, d, a)))) face := by
  have hac : b62NormVertexCode a < b62NormVertexCode c := by omega
  have had : b62NormVertexCode a < b62NormVertexCode d := by omega
  have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
  have habLe : b62NormVertexCode a ≤ b62NormVertexCode b := Nat.le_of_lt hab
  have hbaNotLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode a := by omega
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hcaNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  have hadLe : b62NormVertexCode a ≤ b62NormVertexCode d := Nat.le_of_lt had
  have hdaNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode a := by omega
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have hcbNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have hbdLe : b62NormVertexCode b ≤ b62NormVertexCode d := Nat.le_of_lt hbd
  have hdbNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode b := by omega
  have hcdLe : b62NormVertexCode c ≤ b62NormVertexCode d := Nat.le_of_lt hcd
  have hdcNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode c := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hbaNe : b ≠ a := fun h => habNe h.symm
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hcaNe : c ≠ a := fun h => hacNe h.symm
  have hadNe : a ≠ d := by intro h; subst d; omega
  have hdaNe : d ≠ a := fun h => hadNe h.symm
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  have hbdNe : b ≠ d := by intro h; subst d; omega
  have hdbNe : d ≠ b := fun h => hbdNe h.symm
  have hcdNe : c ≠ d := by intro h; subst d; omega
  have hdcNe : d ≠ c := fun h => hcdNe h.symm
  simp [b62TetrahedronUnit, b62NormalizeTetrahedron, b62NormalizeTetrahedronTerms, b62TetrahedronOrientation, b62TetrahedronSortSign, b62SortTetrahedron, b62CompareSwapVertices, b62NormalizeTriangleChain, b62NormalizeTriangleTerms, b62TriangleOrientation, b62SortTriangle, boundary3, chainBoundary, tetraBoundaryGenerator, hab, hbc, hcd, hab, hac, had, hbc, hbd, hcd, hbaNotLe, hcaNotLe, hdaNotLe, hcbNotLe, hdbNotLe, hdcNotLe, habLe, hacLe, hadLe, hbcLe, hbdLe, hcdLe, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
  all_goals
    simp only [chainCoefficient]
    by_cases hf1 : (b, c, d) = face
    · subst face
      simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
    · by_cases hf2 : (a, c, d) = face
      · subst face
        simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1]
      · by_cases hf3 : (a, b, d) = face
        · subst face
          simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2]
        · by_cases hf4 : (a, b, c) = face
          · subst face
            simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3]
          · simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3, hf4]


/-- Boundary descent for raw order BDAC under its strict code order. -/
theorem b62_tetra_boundary_order_bdac
    (a b c d : B62NormVertex)
    (hab : b62NormVertexCode a < b62NormVertexCode b)
    (hbc : b62NormVertexCode b < b62NormVertexCode c)
    (hcd : b62NormVertexCode c < b62NormVertexCode d)
    (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62TetrahedronUnit (b, d, a, c)))) face =
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62NormalizeTetrahedron (b, d, a, c)))) face := by
  have hac : b62NormVertexCode a < b62NormVertexCode c := by omega
  have had : b62NormVertexCode a < b62NormVertexCode d := by omega
  have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
  have habLe : b62NormVertexCode a ≤ b62NormVertexCode b := Nat.le_of_lt hab
  have hbaNotLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode a := by omega
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hcaNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  have hadLe : b62NormVertexCode a ≤ b62NormVertexCode d := Nat.le_of_lt had
  have hdaNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode a := by omega
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have hcbNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have hbdLe : b62NormVertexCode b ≤ b62NormVertexCode d := Nat.le_of_lt hbd
  have hdbNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode b := by omega
  have hcdLe : b62NormVertexCode c ≤ b62NormVertexCode d := Nat.le_of_lt hcd
  have hdcNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode c := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hbaNe : b ≠ a := fun h => habNe h.symm
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hcaNe : c ≠ a := fun h => hacNe h.symm
  have hadNe : a ≠ d := by intro h; subst d; omega
  have hdaNe : d ≠ a := fun h => hadNe h.symm
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  have hbdNe : b ≠ d := by intro h; subst d; omega
  have hdbNe : d ≠ b := fun h => hbdNe h.symm
  have hcdNe : c ≠ d := by intro h; subst d; omega
  have hdcNe : d ≠ c := fun h => hcdNe h.symm
  simp [b62TetrahedronUnit, b62NormalizeTetrahedron, b62NormalizeTetrahedronTerms, b62TetrahedronOrientation, b62TetrahedronSortSign, b62SortTetrahedron, b62CompareSwapVertices, b62NormalizeTriangleChain, b62NormalizeTriangleTerms, b62TriangleOrientation, b62SortTriangle, boundary3, chainBoundary, tetraBoundaryGenerator, hab, hbc, hcd, hab, hac, had, hbc, hbd, hcd, hbaNotLe, hcaNotLe, hdaNotLe, hcbNotLe, hdbNotLe, hdcNotLe, habLe, hacLe, hadLe, hbcLe, hbdLe, hcdLe, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
  all_goals
    simp only [chainCoefficient]
    by_cases hf1 : (b, c, d) = face
    · subst face
      simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
    · by_cases hf2 : (a, c, d) = face
      · subst face
        simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1]
      · by_cases hf3 : (a, b, d) = face
        · subst face
          simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2]
        · by_cases hf4 : (a, b, c) = face
          · subst face
            simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3]
          · simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3, hf4]


/-- Boundary descent for raw order BDCA under its strict code order. -/
theorem b62_tetra_boundary_order_bdca
    (a b c d : B62NormVertex)
    (hab : b62NormVertexCode a < b62NormVertexCode b)
    (hbc : b62NormVertexCode b < b62NormVertexCode c)
    (hcd : b62NormVertexCode c < b62NormVertexCode d)
    (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62TetrahedronUnit (b, d, c, a)))) face =
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62NormalizeTetrahedron (b, d, c, a)))) face := by
  have hac : b62NormVertexCode a < b62NormVertexCode c := by omega
  have had : b62NormVertexCode a < b62NormVertexCode d := by omega
  have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
  have habLe : b62NormVertexCode a ≤ b62NormVertexCode b := Nat.le_of_lt hab
  have hbaNotLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode a := by omega
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hcaNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  have hadLe : b62NormVertexCode a ≤ b62NormVertexCode d := Nat.le_of_lt had
  have hdaNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode a := by omega
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have hcbNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have hbdLe : b62NormVertexCode b ≤ b62NormVertexCode d := Nat.le_of_lt hbd
  have hdbNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode b := by omega
  have hcdLe : b62NormVertexCode c ≤ b62NormVertexCode d := Nat.le_of_lt hcd
  have hdcNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode c := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hbaNe : b ≠ a := fun h => habNe h.symm
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hcaNe : c ≠ a := fun h => hacNe h.symm
  have hadNe : a ≠ d := by intro h; subst d; omega
  have hdaNe : d ≠ a := fun h => hadNe h.symm
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  have hbdNe : b ≠ d := by intro h; subst d; omega
  have hdbNe : d ≠ b := fun h => hbdNe h.symm
  have hcdNe : c ≠ d := by intro h; subst d; omega
  have hdcNe : d ≠ c := fun h => hcdNe h.symm
  simp [b62TetrahedronUnit, b62NormalizeTetrahedron, b62NormalizeTetrahedronTerms, b62TetrahedronOrientation, b62TetrahedronSortSign, b62SortTetrahedron, b62CompareSwapVertices, b62NormalizeTriangleChain, b62NormalizeTriangleTerms, b62TriangleOrientation, b62SortTriangle, boundary3, chainBoundary, tetraBoundaryGenerator, hab, hbc, hcd, hab, hac, had, hbc, hbd, hcd, hbaNotLe, hcaNotLe, hdaNotLe, hcbNotLe, hdbNotLe, hdcNotLe, habLe, hacLe, hadLe, hbcLe, hbdLe, hcdLe, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
  all_goals
    simp only [chainCoefficient]
    by_cases hf1 : (b, c, d) = face
    · subst face
      simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
    · by_cases hf2 : (a, c, d) = face
      · subst face
        simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1]
      · by_cases hf3 : (a, b, d) = face
        · subst face
          simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2]
        · by_cases hf4 : (a, b, c) = face
          · subst face
            simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3]
          · simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3, hf4]


/-- Boundary descent for raw order CABD under its strict code order. -/
theorem b62_tetra_boundary_order_cabd
    (a b c d : B62NormVertex)
    (hab : b62NormVertexCode a < b62NormVertexCode b)
    (hbc : b62NormVertexCode b < b62NormVertexCode c)
    (hcd : b62NormVertexCode c < b62NormVertexCode d)
    (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62TetrahedronUnit (c, a, b, d)))) face =
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62NormalizeTetrahedron (c, a, b, d)))) face := by
  have hac : b62NormVertexCode a < b62NormVertexCode c := by omega
  have had : b62NormVertexCode a < b62NormVertexCode d := by omega
  have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
  have habLe : b62NormVertexCode a ≤ b62NormVertexCode b := Nat.le_of_lt hab
  have hbaNotLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode a := by omega
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hcaNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  have hadLe : b62NormVertexCode a ≤ b62NormVertexCode d := Nat.le_of_lt had
  have hdaNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode a := by omega
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have hcbNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have hbdLe : b62NormVertexCode b ≤ b62NormVertexCode d := Nat.le_of_lt hbd
  have hdbNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode b := by omega
  have hcdLe : b62NormVertexCode c ≤ b62NormVertexCode d := Nat.le_of_lt hcd
  have hdcNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode c := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hbaNe : b ≠ a := fun h => habNe h.symm
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hcaNe : c ≠ a := fun h => hacNe h.symm
  have hadNe : a ≠ d := by intro h; subst d; omega
  have hdaNe : d ≠ a := fun h => hadNe h.symm
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  have hbdNe : b ≠ d := by intro h; subst d; omega
  have hdbNe : d ≠ b := fun h => hbdNe h.symm
  have hcdNe : c ≠ d := by intro h; subst d; omega
  have hdcNe : d ≠ c := fun h => hcdNe h.symm
  simp [b62TetrahedronUnit, b62NormalizeTetrahedron, b62NormalizeTetrahedronTerms, b62TetrahedronOrientation, b62TetrahedronSortSign, b62SortTetrahedron, b62CompareSwapVertices, b62NormalizeTriangleChain, b62NormalizeTriangleTerms, b62TriangleOrientation, b62SortTriangle, boundary3, chainBoundary, tetraBoundaryGenerator, hab, hbc, hcd, hab, hac, had, hbc, hbd, hcd, hbaNotLe, hcaNotLe, hdaNotLe, hcbNotLe, hdbNotLe, hdcNotLe, habLe, hacLe, hadLe, hbcLe, hbdLe, hcdLe, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
  all_goals
    simp only [chainCoefficient]
    by_cases hf1 : (b, c, d) = face
    · subst face
      simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
    · by_cases hf2 : (a, c, d) = face
      · subst face
        simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1]
      · by_cases hf3 : (a, b, d) = face
        · subst face
          simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2]
        · by_cases hf4 : (a, b, c) = face
          · subst face
            simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3]
          · simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3, hf4]


/-- Boundary descent for raw order CADB under its strict code order. -/
theorem b62_tetra_boundary_order_cadb
    (a b c d : B62NormVertex)
    (hab : b62NormVertexCode a < b62NormVertexCode b)
    (hbc : b62NormVertexCode b < b62NormVertexCode c)
    (hcd : b62NormVertexCode c < b62NormVertexCode d)
    (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62TetrahedronUnit (c, a, d, b)))) face =
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62NormalizeTetrahedron (c, a, d, b)))) face := by
  have hac : b62NormVertexCode a < b62NormVertexCode c := by omega
  have had : b62NormVertexCode a < b62NormVertexCode d := by omega
  have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
  have habLe : b62NormVertexCode a ≤ b62NormVertexCode b := Nat.le_of_lt hab
  have hbaNotLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode a := by omega
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hcaNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  have hadLe : b62NormVertexCode a ≤ b62NormVertexCode d := Nat.le_of_lt had
  have hdaNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode a := by omega
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have hcbNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have hbdLe : b62NormVertexCode b ≤ b62NormVertexCode d := Nat.le_of_lt hbd
  have hdbNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode b := by omega
  have hcdLe : b62NormVertexCode c ≤ b62NormVertexCode d := Nat.le_of_lt hcd
  have hdcNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode c := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hbaNe : b ≠ a := fun h => habNe h.symm
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hcaNe : c ≠ a := fun h => hacNe h.symm
  have hadNe : a ≠ d := by intro h; subst d; omega
  have hdaNe : d ≠ a := fun h => hadNe h.symm
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  have hbdNe : b ≠ d := by intro h; subst d; omega
  have hdbNe : d ≠ b := fun h => hbdNe h.symm
  have hcdNe : c ≠ d := by intro h; subst d; omega
  have hdcNe : d ≠ c := fun h => hcdNe h.symm
  simp [b62TetrahedronUnit, b62NormalizeTetrahedron, b62NormalizeTetrahedronTerms, b62TetrahedronOrientation, b62TetrahedronSortSign, b62SortTetrahedron, b62CompareSwapVertices, b62NormalizeTriangleChain, b62NormalizeTriangleTerms, b62TriangleOrientation, b62SortTriangle, boundary3, chainBoundary, tetraBoundaryGenerator, hab, hbc, hcd, hab, hac, had, hbc, hbd, hcd, hbaNotLe, hcaNotLe, hdaNotLe, hcbNotLe, hdbNotLe, hdcNotLe, habLe, hacLe, hadLe, hbcLe, hbdLe, hcdLe, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
  all_goals
    simp only [chainCoefficient]
    by_cases hf1 : (b, c, d) = face
    · subst face
      simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
    · by_cases hf2 : (a, c, d) = face
      · subst face
        simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1]
      · by_cases hf3 : (a, b, d) = face
        · subst face
          simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2]
        · by_cases hf4 : (a, b, c) = face
          · subst face
            simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3]
          · simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3, hf4]


/-- Boundary descent for raw order CBAD under its strict code order. -/
theorem b62_tetra_boundary_order_cbad
    (a b c d : B62NormVertex)
    (hab : b62NormVertexCode a < b62NormVertexCode b)
    (hbc : b62NormVertexCode b < b62NormVertexCode c)
    (hcd : b62NormVertexCode c < b62NormVertexCode d)
    (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62TetrahedronUnit (c, b, a, d)))) face =
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62NormalizeTetrahedron (c, b, a, d)))) face := by
  have hac : b62NormVertexCode a < b62NormVertexCode c := by omega
  have had : b62NormVertexCode a < b62NormVertexCode d := by omega
  have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
  have habLe : b62NormVertexCode a ≤ b62NormVertexCode b := Nat.le_of_lt hab
  have hbaNotLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode a := by omega
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hcaNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  have hadLe : b62NormVertexCode a ≤ b62NormVertexCode d := Nat.le_of_lt had
  have hdaNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode a := by omega
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have hcbNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have hbdLe : b62NormVertexCode b ≤ b62NormVertexCode d := Nat.le_of_lt hbd
  have hdbNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode b := by omega
  have hcdLe : b62NormVertexCode c ≤ b62NormVertexCode d := Nat.le_of_lt hcd
  have hdcNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode c := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hbaNe : b ≠ a := fun h => habNe h.symm
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hcaNe : c ≠ a := fun h => hacNe h.symm
  have hadNe : a ≠ d := by intro h; subst d; omega
  have hdaNe : d ≠ a := fun h => hadNe h.symm
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  have hbdNe : b ≠ d := by intro h; subst d; omega
  have hdbNe : d ≠ b := fun h => hbdNe h.symm
  have hcdNe : c ≠ d := by intro h; subst d; omega
  have hdcNe : d ≠ c := fun h => hcdNe h.symm
  simp [b62TetrahedronUnit, b62NormalizeTetrahedron, b62NormalizeTetrahedronTerms, b62TetrahedronOrientation, b62TetrahedronSortSign, b62SortTetrahedron, b62CompareSwapVertices, b62NormalizeTriangleChain, b62NormalizeTriangleTerms, b62TriangleOrientation, b62SortTriangle, boundary3, chainBoundary, tetraBoundaryGenerator, hab, hbc, hcd, hab, hac, had, hbc, hbd, hcd, hbaNotLe, hcaNotLe, hdaNotLe, hcbNotLe, hdbNotLe, hdcNotLe, habLe, hacLe, hadLe, hbcLe, hbdLe, hcdLe, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
  all_goals
    simp only [chainCoefficient]
    by_cases hf1 : (b, c, d) = face
    · subst face
      simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
    · by_cases hf2 : (a, c, d) = face
      · subst face
        simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1]
      · by_cases hf3 : (a, b, d) = face
        · subst face
          simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2]
        · by_cases hf4 : (a, b, c) = face
          · subst face
            simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3]
          · simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3, hf4]


/-- Boundary descent for raw order CBDA under its strict code order. -/
theorem b62_tetra_boundary_order_cbda
    (a b c d : B62NormVertex)
    (hab : b62NormVertexCode a < b62NormVertexCode b)
    (hbc : b62NormVertexCode b < b62NormVertexCode c)
    (hcd : b62NormVertexCode c < b62NormVertexCode d)
    (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62TetrahedronUnit (c, b, d, a)))) face =
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62NormalizeTetrahedron (c, b, d, a)))) face := by
  have hac : b62NormVertexCode a < b62NormVertexCode c := by omega
  have had : b62NormVertexCode a < b62NormVertexCode d := by omega
  have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
  have habLe : b62NormVertexCode a ≤ b62NormVertexCode b := Nat.le_of_lt hab
  have hbaNotLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode a := by omega
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hcaNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  have hadLe : b62NormVertexCode a ≤ b62NormVertexCode d := Nat.le_of_lt had
  have hdaNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode a := by omega
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have hcbNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have hbdLe : b62NormVertexCode b ≤ b62NormVertexCode d := Nat.le_of_lt hbd
  have hdbNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode b := by omega
  have hcdLe : b62NormVertexCode c ≤ b62NormVertexCode d := Nat.le_of_lt hcd
  have hdcNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode c := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hbaNe : b ≠ a := fun h => habNe h.symm
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hcaNe : c ≠ a := fun h => hacNe h.symm
  have hadNe : a ≠ d := by intro h; subst d; omega
  have hdaNe : d ≠ a := fun h => hadNe h.symm
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  have hbdNe : b ≠ d := by intro h; subst d; omega
  have hdbNe : d ≠ b := fun h => hbdNe h.symm
  have hcdNe : c ≠ d := by intro h; subst d; omega
  have hdcNe : d ≠ c := fun h => hcdNe h.symm
  simp [b62TetrahedronUnit, b62NormalizeTetrahedron, b62NormalizeTetrahedronTerms, b62TetrahedronOrientation, b62TetrahedronSortSign, b62SortTetrahedron, b62CompareSwapVertices, b62NormalizeTriangleChain, b62NormalizeTriangleTerms, b62TriangleOrientation, b62SortTriangle, boundary3, chainBoundary, tetraBoundaryGenerator, hab, hbc, hcd, hab, hac, had, hbc, hbd, hcd, hbaNotLe, hcaNotLe, hdaNotLe, hcbNotLe, hdbNotLe, hdcNotLe, habLe, hacLe, hadLe, hbcLe, hbdLe, hcdLe, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
  all_goals
    simp only [chainCoefficient]
    by_cases hf1 : (b, c, d) = face
    · subst face
      simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
    · by_cases hf2 : (a, c, d) = face
      · subst face
        simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1]
      · by_cases hf3 : (a, b, d) = face
        · subst face
          simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2]
        · by_cases hf4 : (a, b, c) = face
          · subst face
            simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3]
          · simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3, hf4]


/-- Boundary descent for raw order CDAB under its strict code order. -/
theorem b62_tetra_boundary_order_cdab
    (a b c d : B62NormVertex)
    (hab : b62NormVertexCode a < b62NormVertexCode b)
    (hbc : b62NormVertexCode b < b62NormVertexCode c)
    (hcd : b62NormVertexCode c < b62NormVertexCode d)
    (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62TetrahedronUnit (c, d, a, b)))) face =
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62NormalizeTetrahedron (c, d, a, b)))) face := by
  have hac : b62NormVertexCode a < b62NormVertexCode c := by omega
  have had : b62NormVertexCode a < b62NormVertexCode d := by omega
  have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
  have habLe : b62NormVertexCode a ≤ b62NormVertexCode b := Nat.le_of_lt hab
  have hbaNotLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode a := by omega
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hcaNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  have hadLe : b62NormVertexCode a ≤ b62NormVertexCode d := Nat.le_of_lt had
  have hdaNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode a := by omega
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have hcbNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have hbdLe : b62NormVertexCode b ≤ b62NormVertexCode d := Nat.le_of_lt hbd
  have hdbNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode b := by omega
  have hcdLe : b62NormVertexCode c ≤ b62NormVertexCode d := Nat.le_of_lt hcd
  have hdcNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode c := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hbaNe : b ≠ a := fun h => habNe h.symm
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hcaNe : c ≠ a := fun h => hacNe h.symm
  have hadNe : a ≠ d := by intro h; subst d; omega
  have hdaNe : d ≠ a := fun h => hadNe h.symm
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  have hbdNe : b ≠ d := by intro h; subst d; omega
  have hdbNe : d ≠ b := fun h => hbdNe h.symm
  have hcdNe : c ≠ d := by intro h; subst d; omega
  have hdcNe : d ≠ c := fun h => hcdNe h.symm
  simp [b62TetrahedronUnit, b62NormalizeTetrahedron, b62NormalizeTetrahedronTerms, b62TetrahedronOrientation, b62TetrahedronSortSign, b62SortTetrahedron, b62CompareSwapVertices, b62NormalizeTriangleChain, b62NormalizeTriangleTerms, b62TriangleOrientation, b62SortTriangle, boundary3, chainBoundary, tetraBoundaryGenerator, hab, hbc, hcd, hab, hac, had, hbc, hbd, hcd, hbaNotLe, hcaNotLe, hdaNotLe, hcbNotLe, hdbNotLe, hdcNotLe, habLe, hacLe, hadLe, hbcLe, hbdLe, hcdLe, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
  all_goals
    simp only [chainCoefficient]
    by_cases hf1 : (b, c, d) = face
    · subst face
      simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
    · by_cases hf2 : (a, c, d) = face
      · subst face
        simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1]
      · by_cases hf3 : (a, b, d) = face
        · subst face
          simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2]
        · by_cases hf4 : (a, b, c) = face
          · subst face
            simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3]
          · simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3, hf4]


/-- Boundary descent for raw order CDBA under its strict code order. -/
theorem b62_tetra_boundary_order_cdba
    (a b c d : B62NormVertex)
    (hab : b62NormVertexCode a < b62NormVertexCode b)
    (hbc : b62NormVertexCode b < b62NormVertexCode c)
    (hcd : b62NormVertexCode c < b62NormVertexCode d)
    (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62TetrahedronUnit (c, d, b, a)))) face =
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62NormalizeTetrahedron (c, d, b, a)))) face := by
  have hac : b62NormVertexCode a < b62NormVertexCode c := by omega
  have had : b62NormVertexCode a < b62NormVertexCode d := by omega
  have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
  have habLe : b62NormVertexCode a ≤ b62NormVertexCode b := Nat.le_of_lt hab
  have hbaNotLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode a := by omega
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hcaNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  have hadLe : b62NormVertexCode a ≤ b62NormVertexCode d := Nat.le_of_lt had
  have hdaNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode a := by omega
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have hcbNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have hbdLe : b62NormVertexCode b ≤ b62NormVertexCode d := Nat.le_of_lt hbd
  have hdbNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode b := by omega
  have hcdLe : b62NormVertexCode c ≤ b62NormVertexCode d := Nat.le_of_lt hcd
  have hdcNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode c := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hbaNe : b ≠ a := fun h => habNe h.symm
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hcaNe : c ≠ a := fun h => hacNe h.symm
  have hadNe : a ≠ d := by intro h; subst d; omega
  have hdaNe : d ≠ a := fun h => hadNe h.symm
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  have hbdNe : b ≠ d := by intro h; subst d; omega
  have hdbNe : d ≠ b := fun h => hbdNe h.symm
  have hcdNe : c ≠ d := by intro h; subst d; omega
  have hdcNe : d ≠ c := fun h => hcdNe h.symm
  simp [b62TetrahedronUnit, b62NormalizeTetrahedron, b62NormalizeTetrahedronTerms, b62TetrahedronOrientation, b62TetrahedronSortSign, b62SortTetrahedron, b62CompareSwapVertices, b62NormalizeTriangleChain, b62NormalizeTriangleTerms, b62TriangleOrientation, b62SortTriangle, boundary3, chainBoundary, tetraBoundaryGenerator, hab, hbc, hcd, hab, hac, had, hbc, hbd, hcd, hbaNotLe, hcaNotLe, hdaNotLe, hcbNotLe, hdbNotLe, hdcNotLe, habLe, hacLe, hadLe, hbcLe, hbdLe, hcdLe, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
  all_goals
    simp only [chainCoefficient]
    by_cases hf1 : (b, c, d) = face
    · subst face
      simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
    · by_cases hf2 : (a, c, d) = face
      · subst face
        simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1]
      · by_cases hf3 : (a, b, d) = face
        · subst face
          simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2]
        · by_cases hf4 : (a, b, c) = face
          · subst face
            simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3]
          · simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3, hf4]


/-- Boundary descent for raw order DABC under its strict code order. -/
theorem b62_tetra_boundary_order_dabc
    (a b c d : B62NormVertex)
    (hab : b62NormVertexCode a < b62NormVertexCode b)
    (hbc : b62NormVertexCode b < b62NormVertexCode c)
    (hcd : b62NormVertexCode c < b62NormVertexCode d)
    (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62TetrahedronUnit (d, a, b, c)))) face =
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62NormalizeTetrahedron (d, a, b, c)))) face := by
  have hac : b62NormVertexCode a < b62NormVertexCode c := by omega
  have had : b62NormVertexCode a < b62NormVertexCode d := by omega
  have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
  have habLe : b62NormVertexCode a ≤ b62NormVertexCode b := Nat.le_of_lt hab
  have hbaNotLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode a := by omega
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hcaNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  have hadLe : b62NormVertexCode a ≤ b62NormVertexCode d := Nat.le_of_lt had
  have hdaNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode a := by omega
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have hcbNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have hbdLe : b62NormVertexCode b ≤ b62NormVertexCode d := Nat.le_of_lt hbd
  have hdbNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode b := by omega
  have hcdLe : b62NormVertexCode c ≤ b62NormVertexCode d := Nat.le_of_lt hcd
  have hdcNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode c := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hbaNe : b ≠ a := fun h => habNe h.symm
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hcaNe : c ≠ a := fun h => hacNe h.symm
  have hadNe : a ≠ d := by intro h; subst d; omega
  have hdaNe : d ≠ a := fun h => hadNe h.symm
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  have hbdNe : b ≠ d := by intro h; subst d; omega
  have hdbNe : d ≠ b := fun h => hbdNe h.symm
  have hcdNe : c ≠ d := by intro h; subst d; omega
  have hdcNe : d ≠ c := fun h => hcdNe h.symm
  simp [b62TetrahedronUnit, b62NormalizeTetrahedron, b62NormalizeTetrahedronTerms, b62TetrahedronOrientation, b62TetrahedronSortSign, b62SortTetrahedron, b62CompareSwapVertices, b62NormalizeTriangleChain, b62NormalizeTriangleTerms, b62TriangleOrientation, b62SortTriangle, boundary3, chainBoundary, tetraBoundaryGenerator, hab, hbc, hcd, hab, hac, had, hbc, hbd, hcd, hbaNotLe, hcaNotLe, hdaNotLe, hcbNotLe, hdbNotLe, hdcNotLe, habLe, hacLe, hadLe, hbcLe, hbdLe, hcdLe, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
  all_goals
    simp only [chainCoefficient]
    by_cases hf1 : (b, c, d) = face
    · subst face
      simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
    · by_cases hf2 : (a, c, d) = face
      · subst face
        simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1]
      · by_cases hf3 : (a, b, d) = face
        · subst face
          simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2]
        · by_cases hf4 : (a, b, c) = face
          · subst face
            simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3]
          · simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3, hf4]


/-- Boundary descent for raw order DACB under its strict code order. -/
theorem b62_tetra_boundary_order_dacb
    (a b c d : B62NormVertex)
    (hab : b62NormVertexCode a < b62NormVertexCode b)
    (hbc : b62NormVertexCode b < b62NormVertexCode c)
    (hcd : b62NormVertexCode c < b62NormVertexCode d)
    (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62TetrahedronUnit (d, a, c, b)))) face =
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62NormalizeTetrahedron (d, a, c, b)))) face := by
  have hac : b62NormVertexCode a < b62NormVertexCode c := by omega
  have had : b62NormVertexCode a < b62NormVertexCode d := by omega
  have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
  have habLe : b62NormVertexCode a ≤ b62NormVertexCode b := Nat.le_of_lt hab
  have hbaNotLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode a := by omega
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hcaNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  have hadLe : b62NormVertexCode a ≤ b62NormVertexCode d := Nat.le_of_lt had
  have hdaNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode a := by omega
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have hcbNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have hbdLe : b62NormVertexCode b ≤ b62NormVertexCode d := Nat.le_of_lt hbd
  have hdbNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode b := by omega
  have hcdLe : b62NormVertexCode c ≤ b62NormVertexCode d := Nat.le_of_lt hcd
  have hdcNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode c := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hbaNe : b ≠ a := fun h => habNe h.symm
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hcaNe : c ≠ a := fun h => hacNe h.symm
  have hadNe : a ≠ d := by intro h; subst d; omega
  have hdaNe : d ≠ a := fun h => hadNe h.symm
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  have hbdNe : b ≠ d := by intro h; subst d; omega
  have hdbNe : d ≠ b := fun h => hbdNe h.symm
  have hcdNe : c ≠ d := by intro h; subst d; omega
  have hdcNe : d ≠ c := fun h => hcdNe h.symm
  simp [b62TetrahedronUnit, b62NormalizeTetrahedron, b62NormalizeTetrahedronTerms, b62TetrahedronOrientation, b62TetrahedronSortSign, b62SortTetrahedron, b62CompareSwapVertices, b62NormalizeTriangleChain, b62NormalizeTriangleTerms, b62TriangleOrientation, b62SortTriangle, boundary3, chainBoundary, tetraBoundaryGenerator, hab, hbc, hcd, hab, hac, had, hbc, hbd, hcd, hbaNotLe, hcaNotLe, hdaNotLe, hcbNotLe, hdbNotLe, hdcNotLe, habLe, hacLe, hadLe, hbcLe, hbdLe, hcdLe, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
  all_goals
    simp only [chainCoefficient]
    by_cases hf1 : (b, c, d) = face
    · subst face
      simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
    · by_cases hf2 : (a, c, d) = face
      · subst face
        simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1]
      · by_cases hf3 : (a, b, d) = face
        · subst face
          simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2]
        · by_cases hf4 : (a, b, c) = face
          · subst face
            simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3]
          · simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3, hf4]


/-- Boundary descent for raw order DBAC under its strict code order. -/
theorem b62_tetra_boundary_order_dbac
    (a b c d : B62NormVertex)
    (hab : b62NormVertexCode a < b62NormVertexCode b)
    (hbc : b62NormVertexCode b < b62NormVertexCode c)
    (hcd : b62NormVertexCode c < b62NormVertexCode d)
    (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62TetrahedronUnit (d, b, a, c)))) face =
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62NormalizeTetrahedron (d, b, a, c)))) face := by
  have hac : b62NormVertexCode a < b62NormVertexCode c := by omega
  have had : b62NormVertexCode a < b62NormVertexCode d := by omega
  have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
  have habLe : b62NormVertexCode a ≤ b62NormVertexCode b := Nat.le_of_lt hab
  have hbaNotLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode a := by omega
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hcaNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  have hadLe : b62NormVertexCode a ≤ b62NormVertexCode d := Nat.le_of_lt had
  have hdaNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode a := by omega
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have hcbNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have hbdLe : b62NormVertexCode b ≤ b62NormVertexCode d := Nat.le_of_lt hbd
  have hdbNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode b := by omega
  have hcdLe : b62NormVertexCode c ≤ b62NormVertexCode d := Nat.le_of_lt hcd
  have hdcNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode c := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hbaNe : b ≠ a := fun h => habNe h.symm
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hcaNe : c ≠ a := fun h => hacNe h.symm
  have hadNe : a ≠ d := by intro h; subst d; omega
  have hdaNe : d ≠ a := fun h => hadNe h.symm
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  have hbdNe : b ≠ d := by intro h; subst d; omega
  have hdbNe : d ≠ b := fun h => hbdNe h.symm
  have hcdNe : c ≠ d := by intro h; subst d; omega
  have hdcNe : d ≠ c := fun h => hcdNe h.symm
  simp [b62TetrahedronUnit, b62NormalizeTetrahedron, b62NormalizeTetrahedronTerms, b62TetrahedronOrientation, b62TetrahedronSortSign, b62SortTetrahedron, b62CompareSwapVertices, b62NormalizeTriangleChain, b62NormalizeTriangleTerms, b62TriangleOrientation, b62SortTriangle, boundary3, chainBoundary, tetraBoundaryGenerator, hab, hbc, hcd, hab, hac, had, hbc, hbd, hcd, hbaNotLe, hcaNotLe, hdaNotLe, hcbNotLe, hdbNotLe, hdcNotLe, habLe, hacLe, hadLe, hbcLe, hbdLe, hcdLe, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
  all_goals
    simp only [chainCoefficient]
    by_cases hf1 : (b, c, d) = face
    · subst face
      simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
    · by_cases hf2 : (a, c, d) = face
      · subst face
        simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1]
      · by_cases hf3 : (a, b, d) = face
        · subst face
          simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2]
        · by_cases hf4 : (a, b, c) = face
          · subst face
            simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3]
          · simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3, hf4]


/-- Boundary descent for raw order DBCA under its strict code order. -/
theorem b62_tetra_boundary_order_dbca
    (a b c d : B62NormVertex)
    (hab : b62NormVertexCode a < b62NormVertexCode b)
    (hbc : b62NormVertexCode b < b62NormVertexCode c)
    (hcd : b62NormVertexCode c < b62NormVertexCode d)
    (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62TetrahedronUnit (d, b, c, a)))) face =
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62NormalizeTetrahedron (d, b, c, a)))) face := by
  have hac : b62NormVertexCode a < b62NormVertexCode c := by omega
  have had : b62NormVertexCode a < b62NormVertexCode d := by omega
  have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
  have habLe : b62NormVertexCode a ≤ b62NormVertexCode b := Nat.le_of_lt hab
  have hbaNotLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode a := by omega
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hcaNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  have hadLe : b62NormVertexCode a ≤ b62NormVertexCode d := Nat.le_of_lt had
  have hdaNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode a := by omega
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have hcbNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have hbdLe : b62NormVertexCode b ≤ b62NormVertexCode d := Nat.le_of_lt hbd
  have hdbNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode b := by omega
  have hcdLe : b62NormVertexCode c ≤ b62NormVertexCode d := Nat.le_of_lt hcd
  have hdcNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode c := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hbaNe : b ≠ a := fun h => habNe h.symm
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hcaNe : c ≠ a := fun h => hacNe h.symm
  have hadNe : a ≠ d := by intro h; subst d; omega
  have hdaNe : d ≠ a := fun h => hadNe h.symm
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  have hbdNe : b ≠ d := by intro h; subst d; omega
  have hdbNe : d ≠ b := fun h => hbdNe h.symm
  have hcdNe : c ≠ d := by intro h; subst d; omega
  have hdcNe : d ≠ c := fun h => hcdNe h.symm
  simp [b62TetrahedronUnit, b62NormalizeTetrahedron, b62NormalizeTetrahedronTerms, b62TetrahedronOrientation, b62TetrahedronSortSign, b62SortTetrahedron, b62CompareSwapVertices, b62NormalizeTriangleChain, b62NormalizeTriangleTerms, b62TriangleOrientation, b62SortTriangle, boundary3, chainBoundary, tetraBoundaryGenerator, hab, hbc, hcd, hab, hac, had, hbc, hbd, hcd, hbaNotLe, hcaNotLe, hdaNotLe, hcbNotLe, hdbNotLe, hdcNotLe, habLe, hacLe, hadLe, hbcLe, hbdLe, hcdLe, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
  all_goals
    simp only [chainCoefficient]
    by_cases hf1 : (b, c, d) = face
    · subst face
      simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
    · by_cases hf2 : (a, c, d) = face
      · subst face
        simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1]
      · by_cases hf3 : (a, b, d) = face
        · subst face
          simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2]
        · by_cases hf4 : (a, b, c) = face
          · subst face
            simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3]
          · simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3, hf4]


/-- Boundary descent for raw order DCAB under its strict code order. -/
theorem b62_tetra_boundary_order_dcab
    (a b c d : B62NormVertex)
    (hab : b62NormVertexCode a < b62NormVertexCode b)
    (hbc : b62NormVertexCode b < b62NormVertexCode c)
    (hcd : b62NormVertexCode c < b62NormVertexCode d)
    (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62TetrahedronUnit (d, c, a, b)))) face =
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62NormalizeTetrahedron (d, c, a, b)))) face := by
  have hac : b62NormVertexCode a < b62NormVertexCode c := by omega
  have had : b62NormVertexCode a < b62NormVertexCode d := by omega
  have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
  have habLe : b62NormVertexCode a ≤ b62NormVertexCode b := Nat.le_of_lt hab
  have hbaNotLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode a := by omega
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hcaNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  have hadLe : b62NormVertexCode a ≤ b62NormVertexCode d := Nat.le_of_lt had
  have hdaNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode a := by omega
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have hcbNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have hbdLe : b62NormVertexCode b ≤ b62NormVertexCode d := Nat.le_of_lt hbd
  have hdbNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode b := by omega
  have hcdLe : b62NormVertexCode c ≤ b62NormVertexCode d := Nat.le_of_lt hcd
  have hdcNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode c := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hbaNe : b ≠ a := fun h => habNe h.symm
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hcaNe : c ≠ a := fun h => hacNe h.symm
  have hadNe : a ≠ d := by intro h; subst d; omega
  have hdaNe : d ≠ a := fun h => hadNe h.symm
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  have hbdNe : b ≠ d := by intro h; subst d; omega
  have hdbNe : d ≠ b := fun h => hbdNe h.symm
  have hcdNe : c ≠ d := by intro h; subst d; omega
  have hdcNe : d ≠ c := fun h => hcdNe h.symm
  simp [b62TetrahedronUnit, b62NormalizeTetrahedron, b62NormalizeTetrahedronTerms, b62TetrahedronOrientation, b62TetrahedronSortSign, b62SortTetrahedron, b62CompareSwapVertices, b62NormalizeTriangleChain, b62NormalizeTriangleTerms, b62TriangleOrientation, b62SortTriangle, boundary3, chainBoundary, tetraBoundaryGenerator, hab, hbc, hcd, hab, hac, had, hbc, hbd, hcd, hbaNotLe, hcaNotLe, hdaNotLe, hcbNotLe, hdbNotLe, hdcNotLe, habLe, hacLe, hadLe, hbcLe, hbdLe, hcdLe, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
  all_goals
    simp only [chainCoefficient]
    by_cases hf1 : (b, c, d) = face
    · subst face
      simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
    · by_cases hf2 : (a, c, d) = face
      · subst face
        simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1]
      · by_cases hf3 : (a, b, d) = face
        · subst face
          simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2]
        · by_cases hf4 : (a, b, c) = face
          · subst face
            simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3]
          · simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3, hf4]


/-- Boundary descent for raw order DCBA under its strict code order. -/
theorem b62_tetra_boundary_order_dcba
    (a b c d : B62NormVertex)
    (hab : b62NormVertexCode a < b62NormVertexCode b)
    (hbc : b62NormVertexCode b < b62NormVertexCode c)
    (hcd : b62NormVertexCode c < b62NormVertexCode d)
    (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62TetrahedronUnit (d, c, b, a)))) face =
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62NormalizeTetrahedron (d, c, b, a)))) face := by
  have hac : b62NormVertexCode a < b62NormVertexCode c := by omega
  have had : b62NormVertexCode a < b62NormVertexCode d := by omega
  have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
  have habLe : b62NormVertexCode a ≤ b62NormVertexCode b := Nat.le_of_lt hab
  have hbaNotLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode a := by omega
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hcaNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  have hadLe : b62NormVertexCode a ≤ b62NormVertexCode d := Nat.le_of_lt had
  have hdaNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode a := by omega
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have hcbNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have hbdLe : b62NormVertexCode b ≤ b62NormVertexCode d := Nat.le_of_lt hbd
  have hdbNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode b := by omega
  have hcdLe : b62NormVertexCode c ≤ b62NormVertexCode d := Nat.le_of_lt hcd
  have hdcNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode c := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hbaNe : b ≠ a := fun h => habNe h.symm
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hcaNe : c ≠ a := fun h => hacNe h.symm
  have hadNe : a ≠ d := by intro h; subst d; omega
  have hdaNe : d ≠ a := fun h => hadNe h.symm
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  have hbdNe : b ≠ d := by intro h; subst d; omega
  have hdbNe : d ≠ b := fun h => hbdNe h.symm
  have hcdNe : c ≠ d := by intro h; subst d; omega
  have hdcNe : d ≠ c := fun h => hcdNe h.symm
  simp [b62TetrahedronUnit, b62NormalizeTetrahedron, b62NormalizeTetrahedronTerms, b62TetrahedronOrientation, b62TetrahedronSortSign, b62SortTetrahedron, b62CompareSwapVertices, b62NormalizeTriangleChain, b62NormalizeTriangleTerms, b62TriangleOrientation, b62SortTriangle, boundary3, chainBoundary, tetraBoundaryGenerator, hab, hbc, hcd, hab, hac, had, hbc, hbd, hcd, hbaNotLe, hcaNotLe, hdaNotLe, hcbNotLe, hdbNotLe, hdcNotLe, habLe, hacLe, hadLe, hbcLe, hbdLe, hcdLe, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
  all_goals
    simp only [chainCoefficient]
    by_cases hf1 : (b, c, d) = face
    · subst face
      simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
    · by_cases hf2 : (a, c, d) = face
      · subst face
        simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1]
      · by_cases hf3 : (a, b, d) = face
        · subst face
          simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2]
        · by_cases hf4 : (a, b, c) = face
          · subst face
            simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3]
          · simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3, hf4]

/-- Normalizing the same triangle with opposite chain coefficients cancels
coefficientwise on the canonical triangle carrier. -/
theorem b62_normalize_triangle_pair_cancels
    (t face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain
        ⟨[(1, t), (-1, t)]⟩) face = 0 := by
  rw [b62_normalize_triangleChain_coefficient]
  by_cases hz : b62TriangleOrientation t = 0
  · simp [b62NormalizeTriangleTerms, hz]
  · by_cases hf : b62SortTriangle t = face <;>
      simp [b62NormalizeTriangleTerms, hz, hf] <;> omega

/-- Two raw triangles whose canonical keys agree and orientation coefficients
sum to zero cancel after triangle normalization. -/
theorem b62_normalize_triangle_oriented_pair_cancels
    (t u face : B62NormTriangle)
    (hsort : b62SortTriangle t = b62SortTriangle u)
    (hsign : b62TriangleOrientation t + b62TriangleOrientation u = 0) :
    chainCoefficient
      (b62NormalizeTriangleChain ⟨[(1, t), (1, u)]⟩) face = 0 := by
  rw [b62_normalize_triangleChain_coefficient]
  by_cases ht : b62TriangleOrientation t = 0
  · have hu : b62TriangleOrientation u = 0 := by omega
    simp [b62NormalizeTriangleTerms, ht, hu]
  · have hu : b62TriangleOrientation u ≠ 0 := by
      intro h
      rw [h] at hsign
      simp [ht] at hsign
    by_cases hf : b62SortTriangle t = face
    · have hfu : b62SortTriangle u = face := by
        calc
          b62SortTriangle u = b62SortTriangle t := hsort.symm
          _ = face := hf
      simp [b62NormalizeTriangleTerms, ht, hu, hf, hfu] <;> omega
    · have hfu : b62SortTriangle u ≠ face := by
        intro h
        exact hf (hsort.trans h)
      simp [b62NormalizeTriangleTerms, ht, hu, hf, hfu] <;> omega

/-- Weighted version of the normalized two-triangle cancellation rule. -/
theorem b62_normalize_triangle_weighted_pair_cancels
    (ct cu : Int) (t u face : B62NormTriangle)
    (hsort : b62SortTriangle t = b62SortTriangle u)
    (hcoeff : ct * b62TriangleOrientation t + cu * b62TriangleOrientation u = 0) :
    chainCoefficient
      (b62NormalizeTriangleChain ⟨[(ct, t), (cu, u)]⟩) face = 0 := by
  rw [b62_normalize_triangleChain_coefficient]
  by_cases ht : b62TriangleOrientation t = 0
  · have hcu : cu * b62TriangleOrientation u = 0 := by simpa [ht] using hcoeff
    by_cases hu : b62TriangleOrientation u = 0
    · simp [b62NormalizeTriangleTerms, ht, hu]
    · by_cases hf : b62SortTriangle t = face
      · have hfu : b62SortTriangle u = face := by
          calc
            b62SortTriangle u = b62SortTriangle t := hsort.symm
            _ = face := hf
        simp [b62NormalizeTriangleTerms, ht, hu, hf, hfu, hcu]
      · have hfu : b62SortTriangle u ≠ face := by
          intro h
          exact hf (hsort.trans h)
        simp [b62NormalizeTriangleTerms, ht, hu, hf, hfu, hcu]
  · by_cases hu : b62TriangleOrientation u = 0
    · have hct : ct * b62TriangleOrientation t = 0 := by simpa [hu] using hcoeff
      simp [b62NormalizeTriangleTerms, ht, hu, hct]
    · by_cases hf : b62SortTriangle t = face
      · have hfu : b62SortTriangle u = face := by
          calc
            b62SortTriangle u = b62SortTriangle t := hsort.symm
            _ = face := hf
        simp [b62NormalizeTriangleTerms, ht, hu, hf, hfu] <;> omega
      · have hfu : b62SortTriangle u ≠ face := by
          intro h
          exact hf (hsort.trans h)
        simp [b62NormalizeTriangleTerms, ht, hu, hf, hfu]

/-- Adjacent repeated vertices cancel in the normalized B4 tetrahedron boundary. -/
theorem b62_degenerate_tetrahedron_boundary_aabc
    (a b c : B62NormVertex) (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain
        (boundary3 (b62TetrahedronUnit (a, a, b, c)))) face = 0 := by
  have hboundary : boundary3 (b62TetrahedronUnit (a, a, b, c)) =
      ⟨[(1, (a, b, c)), (-1, (a, a, c)), (1, (a, a, b)), (-1, (a, b, c))]⟩ := by
    rfl
  have hdeg1 : b62NormalizeTriangleTerms (a, a, c) = [] := by
    simp [b62NormalizeTriangleTerms, b62TriangleOrientation]
  have hdeg2 : b62NormalizeTriangleTerms (a, a, b) = [] := by
    simp [b62NormalizeTriangleTerms, b62TriangleOrientation]
  rw [hboundary]
  have hnorm : b62NormalizeTriangleChain
      ⟨[(1, (a, b, c)), (-1, (a, a, c)), (1, (a, a, b)), (-1, (a, b, c))]⟩ =
    b62NormalizeTriangleChain ⟨[(1, (a, b, c)), (-1, (a, b, c))]⟩ := by
    simp [b62NormalizeTriangleChain, hdeg1, hdeg2]
  rw [hnorm]
  exact b62_normalize_triangle_pair_cancels (a, b, c) face

/-- A finite-ordering helper for three pairwise distinct natural codes. -/
theorem b62_three_codes_strict_order
    (x y z : Nat) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (x < y ∧ y < z) ∨ (x < z ∧ z < y) ∨ (z < x ∧ x < y) ∨
    (y < x ∧ x < z) ∨ (y < z ∧ z < x) ∨ (z < y ∧ y < x) := by
  by_cases hxy' : x < y
  · by_cases hyz' : y < z
    · exact Or.inl ⟨hxy', hyz'⟩
    · have hzy' : z < y := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hyz') (Ne.symm hyz)
      by_cases hxz' : x < z
      · exact Or.inr (Or.inl ⟨hxz', hzy'⟩)
      · have hzx' : z < x := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hxz') (Ne.symm hxz)
        exact Or.inr (Or.inr (Or.inl ⟨hzx', hxy'⟩))
  · have hyx' : y < x := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hxy') (Ne.symm hxy)
    by_cases hxz' : x < z
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hyx', hxz'⟩)))
    · have hzx' : z < x := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hxz') (Ne.symm hxz)
      by_cases hyz' : y < z
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hyz', hzx'⟩))))
      · have hzy' : z < y := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hyz') (Ne.symm hyz)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hzy', hyx'⟩))))

/-- Swapping the last two entries preserves the canonical triangle key and
negates its orientation coefficient when all three vertices are distinct. -/
theorem b62_triangle_swap_last_data
    (a b c : B62NormVertex)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    b62SortTriangle (a, b, c) = b62SortTriangle (a, c, b) ∧
    b62TriangleOrientation (a, b, c) + b62TriangleOrientation (a, c, b) = 0 := by
  have habCode : b62NormVertexCode a ≠ b62NormVertexCode b := fun h => hab (b62NormVertexCode_injective h)
  have hacCode : b62NormVertexCode a ≠ b62NormVertexCode c := fun h => hac (b62NormVertexCode_injective h)
  have hbcCode : b62NormVertexCode b ≠ b62NormVertexCode c := fun h => hbc (b62NormVertexCode_injective h)
  have hba : b ≠ a := fun h => hab h.symm
  have hca : c ≠ a := fun h => hac h.symm
  have hcb : c ≠ b := fun h => hbc h.symm
  have horder := b62_three_codes_strict_order
    (b62NormVertexCode a) (b62NormVertexCode b) (b62NormVertexCode c)
    habCode hacCode hbcCode
  rcases horder with h1 | h2 | h3 | h4 | h5 | h6
  · rcases h1 with ⟨habLt, hbcLt⟩
    have hacLt := Nat.lt_trans habLt hbcLt
    simp [b62SortTriangle, b62TriangleOrientation, hab, hac, hbc, hba, hca, hcb,
      Nat.le_of_lt habLt, Nat.not_le_of_gt habLt,
      Nat.le_of_lt hacLt, Nat.not_le_of_gt hacLt,
      Nat.le_of_lt hbcLt, Nat.not_le_of_gt hbcLt]
  · rcases h2 with ⟨hacLt, hcbLt⟩
    have habLt := Nat.lt_trans hacLt hcbLt
    simp [b62SortTriangle, b62TriangleOrientation, hab, hac, hbc, hba, hca, hcb,
      Nat.le_of_lt hacLt, Nat.not_le_of_gt hacLt,
      Nat.le_of_lt habLt, Nat.not_le_of_gt habLt,
      Nat.le_of_lt hcbLt, Nat.not_le_of_gt hcbLt]
  · rcases h3 with ⟨hcaLt, habLt⟩
    have hcbLt := Nat.lt_trans hcaLt habLt
    simp [b62SortTriangle, b62TriangleOrientation, hab, hac, hbc, hba, hca, hcb,
      Nat.le_of_lt hcaLt, Nat.not_le_of_gt hcaLt,
      Nat.le_of_lt habLt, Nat.not_le_of_gt habLt,
      Nat.le_of_lt hcbLt, Nat.not_le_of_gt hcbLt]
  · rcases h4 with ⟨hbaLt, hacLt⟩
    have hbcLt := Nat.lt_trans hbaLt hacLt
    simp [b62SortTriangle, b62TriangleOrientation, hab, hac, hbc, hba, hca, hcb,
      Nat.le_of_lt hbaLt, Nat.not_le_of_gt hbaLt,
      Nat.le_of_lt hacLt, Nat.not_le_of_gt hacLt,
      Nat.le_of_lt hbcLt, Nat.not_le_of_gt hbcLt]
  · rcases h5 with ⟨hbcLt, hcaLt⟩
    have hbaLt := Nat.lt_trans hbcLt hcaLt
    simp [b62SortTriangle, b62TriangleOrientation, hab, hac, hbc, hba, hca, hcb,
      Nat.le_of_lt hbcLt, Nat.not_le_of_gt hbcLt,
      Nat.le_of_lt hcaLt, Nat.not_le_of_gt hcaLt,
      Nat.le_of_lt hbaLt, Nat.not_le_of_gt hbaLt]
  · rcases h6 with ⟨hcbLt, hbaLt⟩
    have hcaLt := Nat.lt_trans hcbLt hbaLt
    simp [b62SortTriangle, b62TriangleOrientation, hab, hac, hbc, hba, hca, hcb,
      Nat.le_of_lt hcbLt, Nat.not_le_of_gt hcbLt,
      Nat.le_of_lt hbaLt, Nat.not_le_of_gt hbaLt,
      Nat.le_of_lt hcaLt, Nat.not_le_of_gt hcaLt]

/-- Swapping the first two entries preserves the canonical triangle key and
negates its orientation coefficient when all three vertices are distinct. -/
theorem b62_triangle_swap_first_data
    (a b c : B62NormVertex)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    b62SortTriangle (a, b, c) = b62SortTriangle (b, a, c) ∧
    b62TriangleOrientation (a, b, c) + b62TriangleOrientation (b, a, c) = 0 := by
  have habCode : b62NormVertexCode a ≠ b62NormVertexCode b := fun h => hab (b62NormVertexCode_injective h)
  have hacCode : b62NormVertexCode a ≠ b62NormVertexCode c := fun h => hac (b62NormVertexCode_injective h)
  have hbcCode : b62NormVertexCode b ≠ b62NormVertexCode c := fun h => hbc (b62NormVertexCode_injective h)
  have hba : b ≠ a := fun h => hab h.symm
  have hca : c ≠ a := fun h => hac h.symm
  have hcb : c ≠ b := fun h => hbc h.symm
  have horder := b62_three_codes_strict_order
    (b62NormVertexCode a) (b62NormVertexCode b) (b62NormVertexCode c)
    habCode hacCode hbcCode
  rcases horder with h1 | h2 | h3 | h4 | h5 | h6
  · rcases h1 with ⟨habLt, hbcLt⟩
    have hacLt := Nat.lt_trans habLt hbcLt
    simp [b62SortTriangle, b62TriangleOrientation, hab, hac, hbc, hba, hca, hcb,
      Nat.le_of_lt habLt, Nat.not_le_of_gt habLt,
      Nat.le_of_lt hacLt, Nat.not_le_of_gt hacLt,
      Nat.le_of_lt hbcLt, Nat.not_le_of_gt hbcLt]
  · rcases h2 with ⟨hacLt, hcbLt⟩
    have habLt := Nat.lt_trans hacLt hcbLt
    simp [b62SortTriangle, b62TriangleOrientation, hab, hac, hbc, hba, hca, hcb,
      Nat.le_of_lt hacLt, Nat.not_le_of_gt hacLt,
      Nat.le_of_lt habLt, Nat.not_le_of_gt habLt,
      Nat.le_of_lt hcbLt, Nat.not_le_of_gt hcbLt]
  · rcases h3 with ⟨hcaLt, habLt⟩
    have hcbLt := Nat.lt_trans hcaLt habLt
    simp [b62SortTriangle, b62TriangleOrientation, hab, hac, hbc, hba, hca, hcb,
      Nat.le_of_lt hcaLt, Nat.not_le_of_gt hcaLt,
      Nat.le_of_lt habLt, Nat.not_le_of_gt habLt,
      Nat.le_of_lt hcbLt, Nat.not_le_of_gt hcbLt]
  · rcases h4 with ⟨hbaLt, hacLt⟩
    have hbcLt := Nat.lt_trans hbaLt hacLt
    simp [b62SortTriangle, b62TriangleOrientation, hab, hac, hbc, hba, hca, hcb,
      Nat.le_of_lt hbaLt, Nat.not_le_of_gt hbaLt,
      Nat.le_of_lt hacLt, Nat.not_le_of_gt hacLt,
      Nat.le_of_lt hbcLt, Nat.not_le_of_gt hbcLt]
  · rcases h5 with ⟨hbcLt, hcaLt⟩
    have hbaLt := Nat.lt_trans hbcLt hcaLt
    simp [b62SortTriangle, b62TriangleOrientation, hab, hac, hbc, hba, hca, hcb,
      Nat.le_of_lt hbcLt, Nat.not_le_of_gt hbcLt,
      Nat.le_of_lt hcaLt, Nat.not_le_of_gt hcaLt,
      Nat.le_of_lt hbaLt, Nat.not_le_of_gt hbaLt]
  · rcases h6 with ⟨hcbLt, hbaLt⟩
    have hcaLt := Nat.lt_trans hcbLt hbaLt
    simp [b62SortTriangle, b62TriangleOrientation, hab, hac, hbc, hba, hca, hcb,
      Nat.le_of_lt hcbLt, Nat.not_le_of_gt hcbLt,
      Nat.le_of_lt hbaLt, Nat.not_le_of_gt hbaLt,
      Nat.le_of_lt hcaLt, Nat.not_le_of_gt hcaLt]

/-- Opposite equal weights on a first-entry transposition cancel, including
the cases where one or more vertices coincide. -/
theorem b62_normalize_triangle_swap_first_negative_pair
    (a b c : B62NormVertex) (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain ⟨[(-1, (b, a, c)), (-1, (a, b, c))]⟩) face = 0 := by
  by_cases hab : a = b
  · subst b
    simp [chainCoefficient, b62NormalizeTriangleChain, b62NormalizeTriangleTerms,
      b62TriangleOrientation]
  · by_cases hac : a = c
    · subst c
      simp [chainCoefficient, b62NormalizeTriangleChain, b62NormalizeTriangleTerms,
        b62TriangleOrientation]
    · by_cases hbc : b = c
      · subst c
        simp [chainCoefficient, b62NormalizeTriangleChain, b62NormalizeTriangleTerms,
          b62TriangleOrientation]
      · have hba : b ≠ a := fun h => hab h.symm
        have hca : c ≠ a := fun h => hac h.symm
        have hcb : c ≠ b := fun h => hbc h.symm
        have hdata := b62_triangle_swap_first_data a b c hab hac hbc
        have hcoeff :
            (-1 : Int) * b62TriangleOrientation (b, a, c) +
              (-1 : Int) * b62TriangleOrientation (a, b, c) = 0 := by omega
        exact b62_normalize_triangle_weighted_pair_cancels
          (-1) (-1) (b, a, c) (a, b, c) face hdata.1.symm hcoeff

/-- Equal positive weights on a last-entry transposition cancel, including
the cases where one or more vertices coincide. -/
theorem b62_normalize_triangle_swap_last_positive_pair
    (a b c : B62NormVertex) (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain ⟨[(1, (a, b, c)), (1, (a, c, b))]⟩) face = 0 := by
  by_cases hab : a = b
  · subst b
    simp [chainCoefficient, b62NormalizeTriangleChain, b62NormalizeTriangleTerms,
      b62TriangleOrientation]
  · by_cases hac : a = c
    · subst c
      simp [chainCoefficient, b62NormalizeTriangleChain, b62NormalizeTriangleTerms,
        b62TriangleOrientation]
    · by_cases hbc : b = c
      · subst c
        simp [chainCoefficient, b62NormalizeTriangleChain, b62NormalizeTriangleTerms,
          b62TriangleOrientation]
      · have hba : b ≠ a := fun h => hab h.symm
        have hca : c ≠ a := fun h => hac h.symm
        have hcb : c ≠ b := fun h => hbc h.symm
        have hdata := b62_triangle_swap_last_data a b c hab hac hbc
        exact b62_normalize_triangle_weighted_pair_cancels
          1 1 (a, b, c) (a, c, b) face hdata.1 (by simpa using hdata.2)

/-- A cyclically related pair with opposite chain weights cancels, including
all degenerate triples. -/
theorem b62_normalize_triangle_cycle_opposite_pair
    (a b c : B62NormVertex) (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain ⟨[(1, (b, a, c)), (-1, (a, c, b))]⟩) face = 0 := by
  by_cases hab : a = b
  · subst b
    simp [chainCoefficient, b62NormalizeTriangleChain,
      b62NormalizeTriangleTerms, b62TriangleOrientation]
  · by_cases hac : a = c
    · subst c
      simp [chainCoefficient, b62NormalizeTriangleChain,
        b62NormalizeTriangleTerms, b62TriangleOrientation]
    · by_cases hbc : b = c
      · subst c
        simp [chainCoefficient, b62NormalizeTriangleChain,
          b62NormalizeTriangleTerms, b62TriangleOrientation]
      · have hfirst := b62_triangle_swap_first_data a b c hab hac hbc
        have hlast := b62_triangle_swap_last_data a b c hab hac hbc
        have hsort : b62SortTriangle (b, a, c) = b62SortTriangle (a, c, b) :=
          hfirst.1.symm.trans hlast.1
        have hcoeff :
            (1 : Int) * b62TriangleOrientation (b, a, c) +
              (-1 : Int) * b62TriangleOrientation (a, c, b) = 0 := by omega
        exact b62_normalize_triangle_weighted_pair_cancels
          1 (-1) (b, a, c) (a, c, b) face hsort hcoeff

/-- Repetition between the first and fourth slots cancels after triangle
normalization. -/
theorem b62_degenerate_tetrahedron_boundary_abca
    (a b c : B62NormVertex) (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain
        (boundary3 (b62TetrahedronUnit (a, b, c, a)))) face = 0 := by
  have hboundary : boundary3 (b62TetrahedronUnit (a, b, c, a)) =
      ⟨[(1, (b, c, a)), (-1, (b, a, a)), (1, (b, a, c)), (-1, (a, c, a))]⟩ := by
    rfl
  have hdeg1 : b62NormalizeTriangleTerms (b, a, a) = [] := by
    simp [b62NormalizeTriangleTerms, b62TriangleOrientation]
  have hdeg2 : b62NormalizeTriangleTerms (a, c, a) = [] := by
    simp [b62NormalizeTriangleTerms, b62TriangleOrientation]
  rw [hboundary]
  have hnorm : b62NormalizeTriangleChain
      ⟨[(1, (b, c, a)), (-1, (b, a, a)), (1, (b, a, c)), (-1, (a, c, a))]⟩ =
    b62NormalizeTriangleChain ⟨[(1, (b, c, a)), (1, (b, a, c))]⟩ := by
    simp [b62NormalizeTriangleChain, hdeg1, hdeg2]
  rw [hnorm]
  exact b62_normalize_triangle_swap_last_positive_pair b c a face

/-- Repetition in the middle two slots cancels after first-entry normalization. -/
theorem b62_degenerate_tetrahedron_boundary_abbc
    (a b c : B62NormVertex) (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain
        (boundary3 (b62TetrahedronUnit (a, b, b, c)))) face = 0 := by
  have hboundary : boundary3 (b62TetrahedronUnit (a, b, b, c)) =
      ⟨[(1, (b, b, c)), (-1, (b, a, c)), (1, (b, a, b)), (-1, (a, b, c))]⟩ := by
    rfl
  have hdeg1 : b62NormalizeTriangleTerms (b, b, c) = [] := by
    simp [b62NormalizeTriangleTerms, b62TriangleOrientation]
  have hdeg2 : b62NormalizeTriangleTerms (b, a, b) = [] := by
    simp [b62NormalizeTriangleTerms, b62TriangleOrientation]
  rw [hboundary]
  have hnorm : b62NormalizeTriangleChain
      ⟨[(1, (b, b, c)), (-1, (b, a, c)), (1, (b, a, b)), (-1, (a, b, c))]⟩ =
    b62NormalizeTriangleChain ⟨[(-1, (b, a, c)), (-1, (a, b, c))]⟩ := by
    simp [b62NormalizeTriangleChain, hdeg1, hdeg2]
  rw [hnorm]
  exact b62_normalize_triangle_swap_first_negative_pair a b c face

/-- Repetition in the last two slots leaves two identical faces with opposite
B4 boundary coefficients. -/
theorem b62_degenerate_tetrahedron_boundary_abcc
    (a b c : B62NormVertex) (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain
        (boundary3 (b62TetrahedronUnit (a, b, c, c)))) face = 0 := by
  have hboundary : boundary3 (b62TetrahedronUnit (a, b, c, c)) =
      ⟨[(1, (b, c, c)), (-1, (b, a, c)), (1, (b, a, c)), (-1, (a, c, c))]⟩ := by
    rfl
  have hdeg1 : b62NormalizeTriangleTerms (b, c, c) = [] := by
    simp [b62NormalizeTriangleTerms, b62TriangleOrientation]
  have hdeg2 : b62NormalizeTriangleTerms (a, c, c) = [] := by
    simp [b62NormalizeTriangleTerms, b62TriangleOrientation]
  rw [hboundary]
  have hnorm : b62NormalizeTriangleChain
      ⟨[(1, (b, c, c)), (-1, (b, a, c)), (1, (b, a, c)), (-1, (a, c, c))]⟩ =
    b62NormalizeTriangleChain ⟨[(-1, (b, a, c)), (1, (b, a, c))]⟩ := by
    simp [b62NormalizeTriangleChain, hdeg1, hdeg2]
  rw [hnorm]
  have hcoeff :
      (-1 : Int) * b62TriangleOrientation (b, a, c) +
        (1 : Int) * b62TriangleOrientation (b, a, c) = 0 := by omega
  exact b62_normalize_triangle_weighted_pair_cancels
    (-1) 1 (b, a, c) (b, a, c) face rfl hcoeff

/-- Repetition between the second and fourth slots leaves a cyclic pair of
opposite weights. -/
theorem b62_degenerate_tetrahedron_boundary_abcb
    (a b c : B62NormVertex) (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain
        (boundary3 (b62TetrahedronUnit (a, b, c, b)))) face = 0 := by
  have hboundary : boundary3 (b62TetrahedronUnit (a, b, c, b)) =
      ⟨[(1, (b, c, b)), (-1, (b, a, b)), (1, (b, a, c)), (-1, (a, c, b))]⟩ := by
    rfl
  have hdeg1 : b62NormalizeTriangleTerms (b, c, b) = [] := by
    simp [b62NormalizeTriangleTerms, b62TriangleOrientation]
  have hdeg2 : b62NormalizeTriangleTerms (b, a, b) = [] := by
    simp [b62NormalizeTriangleTerms, b62TriangleOrientation]
  rw [hboundary]
  have hnorm : b62NormalizeTriangleChain
      ⟨[(1, (b, c, b)), (-1, (b, a, b)), (1, (b, a, c)), (-1, (a, c, b))]⟩ =
    b62NormalizeTriangleChain ⟨[(1, (b, a, c)), (-1, (a, c, b))]⟩ := by
    simp [b62NormalizeTriangleChain, hdeg1, hdeg2]
  rw [hnorm]
  exact b62_normalize_triangle_cycle_opposite_pair a b c face

/-- Repetition in the first and third slots leaves two identical faces with
opposite B4 boundary coefficients; the other two faces normalize to zero. -/
theorem b62_degenerate_tetrahedron_boundary_abac
    (a b c : B62NormVertex) (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain
        (boundary3 (b62TetrahedronUnit (a, b, a, c)))) face = 0 := by
  have hboundary : boundary3 (b62TetrahedronUnit (a, b, a, c)) =
      ⟨[(1, (b, a, c)), (-1, (b, a, c)), (1, (b, a, a)), (-1, (a, a, c))]⟩ := by
    rfl
  have hdeg1 : b62NormalizeTriangleTerms (b, a, a) = [] := by
    simp [b62NormalizeTriangleTerms, b62TriangleOrientation]
  have hdeg2 : b62NormalizeTriangleTerms (a, a, c) = [] := by
    simp [b62NormalizeTriangleTerms, b62TriangleOrientation]
  rw [hboundary]
  have hnorm : b62NormalizeTriangleChain
      ⟨[(1, (b, a, c)), (-1, (b, a, c)), (1, (b, a, a)), (-1, (a, a, c))]⟩ =
    b62NormalizeTriangleChain ⟨[(1, (b, a, c)), (-1, (b, a, c))]⟩ := by
    simp [b62NormalizeTriangleChain, hdeg1, hdeg2]
  rw [hnorm]
  exact b62_normalize_triangle_pair_cancels (b, a, c) face

/-- Every tetrahedron with a repeated vertex has zero normalized B4 boundary.
The six branches cover all possible equal-position pairs in a four-tuple. -/
theorem b62_degenerate_tetrahedron_boundary
    (a b c d : B62NormVertex)
    (hdeg : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d)
    (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain
        (boundary3 (b62TetrahedronUnit (a, b, c, d)))) face = 0 := by
  rcases hdeg with hab | hac | had | hbc | hbd | hcd
  · subst b
    exact b62_degenerate_tetrahedron_boundary_aabc a c d face
  · subst c
    exact b62_degenerate_tetrahedron_boundary_abac a b d face
  · subst d
    exact b62_degenerate_tetrahedron_boundary_abca a b c face
  · subst c
    exact b62_degenerate_tetrahedron_boundary_abbc a b d face
  · subst d
    exact b62_degenerate_tetrahedron_boundary_abcb a b c face
  · subst d
    exact b62_degenerate_tetrahedron_boundary_abcc a b c face

/-- Finite strict-order partition for four pairwise distinct vertex codes. -/
theorem b62_four_codes_strict_order
    (a b c d : B62NormVertex)
    (hab : b62NormVertexCode a ≠ b62NormVertexCode b)
    (hac : b62NormVertexCode a ≠ b62NormVertexCode c)
    (had : b62NormVertexCode a ≠ b62NormVertexCode d)
    (hbc : b62NormVertexCode b ≠ b62NormVertexCode c)
    (hbd : b62NormVertexCode b ≠ b62NormVertexCode d)
    (hcd : b62NormVertexCode c ≠ b62NormVertexCode d) :
    (b62NormVertexCode a < b62NormVertexCode b ∧ b62NormVertexCode b < b62NormVertexCode c ∧ b62NormVertexCode c < b62NormVertexCode d) ∨
    (b62NormVertexCode a < b62NormVertexCode b ∧ b62NormVertexCode b < b62NormVertexCode d ∧ b62NormVertexCode d < b62NormVertexCode c) ∨
    (b62NormVertexCode a < b62NormVertexCode c ∧ b62NormVertexCode c < b62NormVertexCode b ∧ b62NormVertexCode b < b62NormVertexCode d) ∨
    (b62NormVertexCode a < b62NormVertexCode c ∧ b62NormVertexCode c < b62NormVertexCode d ∧ b62NormVertexCode d < b62NormVertexCode b) ∨
    (b62NormVertexCode a < b62NormVertexCode d ∧ b62NormVertexCode d < b62NormVertexCode b ∧ b62NormVertexCode b < b62NormVertexCode c) ∨
    (b62NormVertexCode a < b62NormVertexCode d ∧ b62NormVertexCode d < b62NormVertexCode c ∧ b62NormVertexCode c < b62NormVertexCode b) ∨
    (b62NormVertexCode b < b62NormVertexCode a ∧ b62NormVertexCode a < b62NormVertexCode c ∧ b62NormVertexCode c < b62NormVertexCode d) ∨
    (b62NormVertexCode b < b62NormVertexCode a ∧ b62NormVertexCode a < b62NormVertexCode d ∧ b62NormVertexCode d < b62NormVertexCode c) ∨
    (b62NormVertexCode b < b62NormVertexCode c ∧ b62NormVertexCode c < b62NormVertexCode a ∧ b62NormVertexCode a < b62NormVertexCode d) ∨
    (b62NormVertexCode b < b62NormVertexCode c ∧ b62NormVertexCode c < b62NormVertexCode d ∧ b62NormVertexCode d < b62NormVertexCode a) ∨
    (b62NormVertexCode b < b62NormVertexCode d ∧ b62NormVertexCode d < b62NormVertexCode a ∧ b62NormVertexCode a < b62NormVertexCode c) ∨
    (b62NormVertexCode b < b62NormVertexCode d ∧ b62NormVertexCode d < b62NormVertexCode c ∧ b62NormVertexCode c < b62NormVertexCode a) ∨
    (b62NormVertexCode c < b62NormVertexCode a ∧ b62NormVertexCode a < b62NormVertexCode b ∧ b62NormVertexCode b < b62NormVertexCode d) ∨
    (b62NormVertexCode c < b62NormVertexCode a ∧ b62NormVertexCode a < b62NormVertexCode d ∧ b62NormVertexCode d < b62NormVertexCode b) ∨
    (b62NormVertexCode c < b62NormVertexCode b ∧ b62NormVertexCode b < b62NormVertexCode a ∧ b62NormVertexCode a < b62NormVertexCode d) ∨
    (b62NormVertexCode c < b62NormVertexCode b ∧ b62NormVertexCode b < b62NormVertexCode d ∧ b62NormVertexCode d < b62NormVertexCode a) ∨
    (b62NormVertexCode c < b62NormVertexCode d ∧ b62NormVertexCode d < b62NormVertexCode a ∧ b62NormVertexCode a < b62NormVertexCode b) ∨
    (b62NormVertexCode c < b62NormVertexCode d ∧ b62NormVertexCode d < b62NormVertexCode b ∧ b62NormVertexCode b < b62NormVertexCode a) ∨
    (b62NormVertexCode d < b62NormVertexCode a ∧ b62NormVertexCode a < b62NormVertexCode b ∧ b62NormVertexCode b < b62NormVertexCode c) ∨
    (b62NormVertexCode d < b62NormVertexCode a ∧ b62NormVertexCode a < b62NormVertexCode c ∧ b62NormVertexCode c < b62NormVertexCode b) ∨
    (b62NormVertexCode d < b62NormVertexCode b ∧ b62NormVertexCode b < b62NormVertexCode a ∧ b62NormVertexCode a < b62NormVertexCode c) ∨
    (b62NormVertexCode d < b62NormVertexCode b ∧ b62NormVertexCode b < b62NormVertexCode c ∧ b62NormVertexCode c < b62NormVertexCode a) ∨
    (b62NormVertexCode d < b62NormVertexCode c ∧ b62NormVertexCode c < b62NormVertexCode a ∧ b62NormVertexCode a < b62NormVertexCode b) ∨
    (b62NormVertexCode d < b62NormVertexCode c ∧ b62NormVertexCode c < b62NormVertexCode b ∧ b62NormVertexCode b < b62NormVertexCode a) := by
  have horder := b62_three_codes_strict_order
    (b62NormVertexCode a) (b62NormVertexCode b) (b62NormVertexCode c) hab hac hbc
  rcases horder with h1 | h2 | h3 | h4 | h5 | h6
  · rcases h1 with ⟨hab, hbc⟩
    by_cases hda : b62NormVertexCode d < b62NormVertexCode a
    ·
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hda, hab, hbc⟩))))))))))))))))))
    · have had : b62NormVertexCode a < b62NormVertexCode d := by omega
      by_cases hdb : b62NormVertexCode d < b62NormVertexCode b
      ·
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨had, hdb, hbc⟩))))
      · have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
        by_cases hdc : b62NormVertexCode d < b62NormVertexCode c
        ·
          exact Or.inr (Or.inl ⟨hab, hbd, hdc⟩)
        · have hcd : b62NormVertexCode c < b62NormVertexCode d := by omega
          exact Or.inl ⟨hab, hbc, hcd⟩
  · rcases h2 with ⟨hac, hcb⟩
    by_cases hda : b62NormVertexCode d < b62NormVertexCode a
    ·
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hda, hac, hcb⟩)))))))))))))))))))
    · have had : b62NormVertexCode a < b62NormVertexCode d := by omega
      by_cases hdc : b62NormVertexCode d < b62NormVertexCode c
      ·
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨had, hdc, hcb⟩)))))
      · have hcd : b62NormVertexCode c < b62NormVertexCode d := by omega
        by_cases hdb : b62NormVertexCode d < b62NormVertexCode b
        ·
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hac, hcd, hdb⟩)))
        · have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
          exact Or.inr (Or.inr (Or.inl ⟨hac, hcb, hbd⟩))
  · rcases h3 with ⟨hca, hab⟩
    by_cases hdc : b62NormVertexCode d < b62NormVertexCode c
    ·
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hdc, hca, hab⟩))))))))))))))))))))))
    · have hcd : b62NormVertexCode c < b62NormVertexCode d := by omega
      by_cases hda : b62NormVertexCode d < b62NormVertexCode a
      ·
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hcd, hda, hab⟩))))))))))))))))
      · have had : b62NormVertexCode a < b62NormVertexCode d := by omega
        by_cases hdb : b62NormVertexCode d < b62NormVertexCode b
        ·
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hca, had, hdb⟩)))))))))))))
        · have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hca, hab, hbd⟩))))))))))))
  · rcases h4 with ⟨hba, hac⟩
    by_cases hdb : b62NormVertexCode d < b62NormVertexCode b
    ·
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hdb, hba, hac⟩))))))))))))))))))))
    · have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
      by_cases hda : b62NormVertexCode d < b62NormVertexCode a
      ·
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbd, hda, hac⟩))))))))))
      · have had : b62NormVertexCode a < b62NormVertexCode d := by omega
        by_cases hdc : b62NormVertexCode d < b62NormVertexCode c
        ·
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hba, had, hdc⟩)))))))
        · have hcd : b62NormVertexCode c < b62NormVertexCode d := by omega
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hba, hac, hcd⟩))))))
  · rcases h5 with ⟨hbc, hca⟩
    by_cases hdb : b62NormVertexCode d < b62NormVertexCode b
    ·
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hdb, hbc, hca⟩)))))))))))))))))))))
    · have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
      by_cases hdc : b62NormVertexCode d < b62NormVertexCode c
      ·
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbd, hdc, hca⟩)))))))))))
      · have hcd : b62NormVertexCode c < b62NormVertexCode d := by omega
        by_cases hda : b62NormVertexCode d < b62NormVertexCode a
        ·
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbc, hcd, hda⟩)))))))))
        · have had : b62NormVertexCode a < b62NormVertexCode d := by omega
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbc, hca, had⟩))))))))
  · rcases h6 with ⟨hcb, hba⟩
    by_cases hdc : b62NormVertexCode d < b62NormVertexCode c
    ·
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hdc, hcb, hba⟩)))))))))))))))))))))))
    · have hcd : b62NormVertexCode c < b62NormVertexCode d := by omega
      by_cases hdb : b62NormVertexCode d < b62NormVertexCode b
      ·
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hcd, hdb, hba⟩)))))))))))))))))
      · have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
        by_cases hda : b62NormVertexCode d < b62NormVertexCode a
        ·
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hcb, hbd, hda⟩)))))))))))))))
        · have had : b62NormVertexCode a < b62NormVertexCode d := by omega
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hcb, hba, had⟩))))))))))))))

/-- Degree-3 boundary-descent contract against B4's exact tetrahedron boundary. -/
def b62_normalize_tetrahedron_boundary_obligation : Prop :=
  ∀ (t : B62NormTetra) (face : B62NormTriangle),
    chainCoefficient
      (b62NormalizeTriangleChain
        (boundary3 (b62TetrahedronUnit t))) face =
    chainCoefficient
      (b62NormalizeTriangleChain
        (boundary3 (b62NormalizeTetrahedron t))) face

/-- Boundary descent for a tetrahedron already in increasing vertex order. -/
theorem b62_sorted_tetrahedron_boundary_abcd
    (a b c d : B62NormVertex)
    (hab : b62NormVertexCode a < b62NormVertexCode b)
    (hbc : b62NormVertexCode b < b62NormVertexCode c)
    (hcd : b62NormVertexCode c < b62NormVertexCode d)
    (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain
        (boundary3 (b62TetrahedronUnit (a, b, c, d)))) face =
    chainCoefficient
      (b62NormalizeTriangleChain
        (boundary3 (b62NormalizeTetrahedron (a, b, c, d)))) face := by
  have hac : b62NormVertexCode a < b62NormVertexCode c := by omega
  have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
  have had : b62NormVertexCode a < b62NormVertexCode d := by omega
  have habLe : b62NormVertexCode a ≤ b62NormVertexCode b := Nat.le_of_lt hab
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have hcdLe : b62NormVertexCode c ≤ b62NormVertexCode d := Nat.le_of_lt hcd
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hbdLe : b62NormVertexCode b ≤ b62NormVertexCode d := Nat.le_of_lt hbd
  have hadLe : b62NormVertexCode a ≤ b62NormVertexCode d := Nat.le_of_lt had
  have hbaNotLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode a := by omega
  have hcbNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have hdcNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode c := by omega
  have hcaNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  have hdbNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode b := by omega
  have hdaNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode a := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hadNe : a ≠ d := by intro h; subst d; omega
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hbdNe : b ≠ d := by intro h; subst d; omega
  have hcdNe : c ≠ d := by intro h; subst d; omega
  simp [b62TetrahedronUnit, b62NormalizeTetrahedron,
    b62NormalizeTetrahedronTerms, b62TetrahedronOrientation,
    b62TetrahedronSortSign, b62SortTetrahedron, b62CompareSwapVertices,
    b62NormalizeTriangleChain, b62NormalizeTriangleTerms,
    b62TriangleOrientation, b62SortTriangle, boundary3, chainBoundary,
    tetraBoundaryGenerator, b62NormalizeEdgeTerms, hab, hbc, hcd, hac, hbd,
    had, habLe, hbcLe, hcdLe, hacLe, hbdLe, hadLe, hbaNotLe, hcbNotLe,
    hdcNotLe, hcaNotLe, hdbNotLe, hdaNotLe,
    habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe]

/-- Boundary descent when the raw tetrahedron swaps its first two vertices. -/
theorem b62_sorted_tetrahedron_boundary_bacd
    (a b c d : B62NormVertex)
    (hba : b62NormVertexCode b < b62NormVertexCode a)
    (hac : b62NormVertexCode a < b62NormVertexCode c)
    (hcd : b62NormVertexCode c < b62NormVertexCode d)
    (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain
        (boundary3 (b62TetrahedronUnit (b, a, c, d)))) face =
    chainCoefficient
      (b62NormalizeTriangleChain
        (boundary3 (b62NormalizeTetrahedron (b, a, c, d)))) face := by
  have hbc : b62NormVertexCode b < b62NormVertexCode c := by omega
  have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
  have had : b62NormVertexCode a < b62NormVertexCode d := by omega
  have habNot : ¬ b62NormVertexCode a < b62NormVertexCode b := by omega
  have habLe : ¬ b62NormVertexCode a ≤ b62NormVertexCode b := by omega
  have hbaLe : b62NormVertexCode b ≤ b62NormVertexCode a := Nat.le_of_lt hba
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hcdLe : b62NormVertexCode c ≤ b62NormVertexCode d := Nat.le_of_lt hcd
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have hbdLe : b62NormVertexCode b ≤ b62NormVertexCode d := Nat.le_of_lt hbd
  have hadLe : b62NormVertexCode a ≤ b62NormVertexCode d := Nat.le_of_lt had
  have hcaNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  have hcbNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have hdaNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode a := by omega
  have hdbNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode b := by omega
  have hdcNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode c := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hbaNe : b ≠ a := fun h => habNe h.symm
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hadNe : a ≠ d := by intro h; subst d; omega
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hbdNe : b ≠ d := by intro h; subst d; omega
  have hcdNe : c ≠ d := by intro h; subst d; omega
  simp [b62TetrahedronUnit, b62NormalizeTetrahedron,
    b62NormalizeTetrahedronTerms, b62TetrahedronOrientation,
    b62TetrahedronSortSign, b62SortTetrahedron, b62CompareSwapVertices,
    b62NormalizeTriangleChain, b62NormalizeTriangleTerms,
    b62TriangleOrientation, b62SortTriangle, boundary3, chainBoundary,
    tetraBoundaryGenerator, b62NormalizeEdgeTerms, hba, hac, hcd, hbc, hbd,
    had, habNot, habLe, hbaLe, hacLe, hcdLe, hbcLe, hbdLe, hadLe,
    hcaNotLe, hcbNotLe, hdaNotLe, hdbNotLe, hdcNotLe,
    habNe, hbaNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe]
  all_goals
    simp only [chainCoefficient]
    by_cases h1 : (b, c, d) = face
    · subst face
      simp [chainCoefficient, hbaNe, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe]
    · by_cases h2 : (a, c, d) = face
      · subst face
        simp [chainCoefficient, hbaNe, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, h1]
      · by_cases h3 : (a, b, d) = face
        · subst face
          simp [chainCoefficient, hbaNe, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, h1, h2]
        · by_cases h4 : (a, b, c) = face
          · subst face
            simp [chainCoefficient, hbaNe, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, h1, h2, h3]
          · simp [chainCoefficient, hbaNe, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe,
              h1, h2, h3, h4]

/-- Boundary descent for raw order BACD under its strict code order. -/
theorem b62_tetra_boundary_order_bacd
    (a b c d : B62NormVertex)
    (hab : b62NormVertexCode a < b62NormVertexCode b)
    (hbc : b62NormVertexCode b < b62NormVertexCode c)
    (hcd : b62NormVertexCode c < b62NormVertexCode d)
    (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62TetrahedronUnit (b, a, c, d)))) face =
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62NormalizeTetrahedron (b, a, c, d)))) face := by
  have hac : b62NormVertexCode a < b62NormVertexCode c := by omega
  have had : b62NormVertexCode a < b62NormVertexCode d := by omega
  have hbd : b62NormVertexCode b < b62NormVertexCode d := by omega
  have habLe : b62NormVertexCode a ≤ b62NormVertexCode b := Nat.le_of_lt hab
  have hbaNotLe : ¬ b62NormVertexCode b ≤ b62NormVertexCode a := by omega
  have hacLe : b62NormVertexCode a ≤ b62NormVertexCode c := Nat.le_of_lt hac
  have hcaNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode a := by omega
  have hadLe : b62NormVertexCode a ≤ b62NormVertexCode d := Nat.le_of_lt had
  have hdaNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode a := by omega
  have hbcLe : b62NormVertexCode b ≤ b62NormVertexCode c := Nat.le_of_lt hbc
  have hcbNotLe : ¬ b62NormVertexCode c ≤ b62NormVertexCode b := by omega
  have hbdLe : b62NormVertexCode b ≤ b62NormVertexCode d := Nat.le_of_lt hbd
  have hdbNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode b := by omega
  have hcdLe : b62NormVertexCode c ≤ b62NormVertexCode d := Nat.le_of_lt hcd
  have hdcNotLe : ¬ b62NormVertexCode d ≤ b62NormVertexCode c := by omega
  have habNe : a ≠ b := by intro h; subst b; omega
  have hbaNe : b ≠ a := fun h => habNe h.symm
  have hacNe : a ≠ c := by intro h; subst c; omega
  have hcaNe : c ≠ a := fun h => hacNe h.symm
  have hadNe : a ≠ d := by intro h; subst d; omega
  have hdaNe : d ≠ a := fun h => hadNe h.symm
  have hbcNe : b ≠ c := by intro h; subst c; omega
  have hcbNe : c ≠ b := fun h => hbcNe h.symm
  have hbdNe : b ≠ d := by intro h; subst d; omega
  have hdbNe : d ≠ b := fun h => hbdNe h.symm
  have hcdNe : c ≠ d := by intro h; subst d; omega
  have hdcNe : d ≠ c := fun h => hcdNe h.symm
  simp [b62TetrahedronUnit, b62NormalizeTetrahedron, b62NormalizeTetrahedronTerms, b62TetrahedronOrientation, b62TetrahedronSortSign, b62SortTetrahedron, b62CompareSwapVertices, b62NormalizeTriangleChain, b62NormalizeTriangleTerms, b62TriangleOrientation, b62SortTriangle, boundary3, chainBoundary, tetraBoundaryGenerator, hab, hbc, hcd, hab, hac, had, hbc, hbd, hcd, hbaNotLe, hcaNotLe, hdaNotLe, hcbNotLe, hdbNotLe, hdcNotLe, habLe, hacLe, hadLe, hbcLe, hbdLe, hcdLe, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
  all_goals
    simp only [chainCoefficient]
    by_cases hf1 : (b, c, d) = face
    · subst face
      simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe]
    · by_cases hf2 : (a, c, d) = face
      · subst face
        simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1]
      · by_cases hf3 : (a, b, d) = face
        · subst face
          simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2]
        · by_cases hf4 : (a, b, c) = face
          · subst face
            simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3]
          · simp [chainCoefficient, habNe, hacNe, hadNe, hbcNe, hbdNe, hcdNe, hbaNe, hcaNe, hdaNe, hcbNe, hdbNe, hdcNe, hf1, hf2, hf3, hf4]



/-- The coefficientwise C³ boundary-descent contract holds for every raw
ordered tetrahedron on the declared 3×3×3 B4 carrier. -/
theorem b62_normalize_tetrahedron_boundary_obligation_holds :
    b62_normalize_tetrahedron_boundary_obligation := by
  intro t face
  rcases t with ⟨a, b, c, d⟩
  by_cases hdeg : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d
  · have hleft := b62_degenerate_tetrahedron_boundary a b c d hdeg face
    have hright :
        chainCoefficient
          (b62NormalizeTriangleChain
            (boundary3 (b62NormalizeTetrahedron (a, b, c, d)))) face = 0 := by
      simp [b62NormalizeTetrahedron, b62NormalizeTetrahedronTerms,
        b62TetrahedronOrientation, hdeg, boundary3, chainBoundary,
        chainCoefficient, b62NormalizeTriangleChain]
    rw [hleft, hright]
  · have hab : b62NormVertexCode a ≠ b62NormVertexCode b := by
      intro h; exact hdeg (Or.inl (b62NormVertexCode_injective h))
    have hac : b62NormVertexCode a ≠ b62NormVertexCode c := by
      intro h; exact hdeg (Or.inr (Or.inl (b62NormVertexCode_injective h)))
    have had : b62NormVertexCode a ≠ b62NormVertexCode d := by
      intro h; exact hdeg (Or.inr (Or.inr (Or.inl (b62NormVertexCode_injective h))))
    have hbc : b62NormVertexCode b ≠ b62NormVertexCode c := by
      intro h; exact hdeg (Or.inr (Or.inr (Or.inr (Or.inl (b62NormVertexCode_injective h)))))
    have hbd : b62NormVertexCode b ≠ b62NormVertexCode d := by
      intro h; exact hdeg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (b62NormVertexCode_injective h))))))
    have hcd : b62NormVertexCode c ≠ b62NormVertexCode d := by
      intro h; exact hdeg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (b62NormVertexCode_injective h))))))
    have horder := b62_four_codes_strict_order a b c d hab hac had hbc hbd hcd
    rcases horder with hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6 | hcase7 | hcase8 | hcase9 | hcase10 | hcase11 | hcase12 | hcase13 | hcase14 | hcase15 | hcase16 | hcase17 | hcase18 | hcase19 | hcase20 | hcase21 | hcase22 | hcase23 | hcase24
    · rcases hcase1 with ⟨h1, h2, h3⟩
      exact b62_sorted_tetrahedron_boundary_abcd a b c d h1 h2 h3 face
    · rcases hcase2 with ⟨h1, h2, h3⟩
      exact b62_tetra_boundary_order_abdc a b d c h1 h2 h3 face
    · rcases hcase3 with ⟨h1, h2, h3⟩
      exact b62_tetra_boundary_order_acbd a c b d h1 h2 h3 face
    · rcases hcase4 with ⟨h1, h2, h3⟩
      exact b62_tetra_boundary_order_adbc a c d b h1 h2 h3 face
    · rcases hcase5 with ⟨h1, h2, h3⟩
      exact b62_tetra_boundary_order_acdb a d b c h1 h2 h3 face
    · rcases hcase6 with ⟨h1, h2, h3⟩
      exact b62_tetra_boundary_order_adcb a d c b h1 h2 h3 face
    · rcases hcase7 with ⟨h1, h2, h3⟩
      exact b62_tetra_boundary_order_bacd b a c d h1 h2 h3 face
    · rcases hcase8 with ⟨h1, h2, h3⟩
      exact b62_tetra_boundary_order_badc b a d c h1 h2 h3 face
    · rcases hcase9 with ⟨h1, h2, h3⟩
      exact b62_tetra_boundary_order_cabd b c a d h1 h2 h3 face
    · rcases hcase10 with ⟨h1, h2, h3⟩
      exact b62_tetra_boundary_order_dabc b c d a h1 h2 h3 face
    · rcases hcase11 with ⟨h1, h2, h3⟩
      exact b62_tetra_boundary_order_cadb b d a c h1 h2 h3 face
    · rcases hcase12 with ⟨h1, h2, h3⟩
      exact b62_tetra_boundary_order_dacb b d c a h1 h2 h3 face
    · rcases hcase13 with ⟨h1, h2, h3⟩
      exact b62_tetra_boundary_order_bcad c a b d h1 h2 h3 face
    · rcases hcase14 with ⟨h1, h2, h3⟩
      exact b62_tetra_boundary_order_bdac c a d b h1 h2 h3 face
    · rcases hcase15 with ⟨h1, h2, h3⟩
      exact b62_tetra_boundary_order_cbad c b a d h1 h2 h3 face
    · rcases hcase16 with ⟨h1, h2, h3⟩
      exact b62_tetra_boundary_order_dbac c b d a h1 h2 h3 face
    · rcases hcase17 with ⟨h1, h2, h3⟩
      exact b62_tetra_boundary_order_cdab c d a b h1 h2 h3 face
    · rcases hcase18 with ⟨h1, h2, h3⟩
      exact b62_tetra_boundary_order_dcab c d b a h1 h2 h3 face
    · rcases hcase19 with ⟨h1, h2, h3⟩
      exact b62_tetra_boundary_order_bcda d a b c h1 h2 h3 face
    · rcases hcase20 with ⟨h1, h2, h3⟩
      exact b62_tetra_boundary_order_bdca d a c b h1 h2 h3 face
    · rcases hcase21 with ⟨h1, h2, h3⟩
      exact b62_tetra_boundary_order_cbda d b a c h1 h2 h3 face
    · rcases hcase22 with ⟨h1, h2, h3⟩
      exact b62_tetra_boundary_order_dbca d b c a h1 h2 h3 face
    · rcases hcase23 with ⟨h1, h2, h3⟩
      exact b62_tetra_boundary_order_cdba d c a b h1 h2 h3 face
    · rcases hcase24 with ⟨h1, h2, h3⟩
      exact b62_tetra_boundary_order_dcba d c b a h1 h2 h3 face
end Block6_1
