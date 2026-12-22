import Block6_1.GeometricShellFixture
import Block6_1.TupleNormalization

/-!
Normalized support correspondence for the finite punctured 3×3×3 carrier.
This module binds the already-proved tuple normalizers to the core-free Kuhn
support predicate; it does not yet construct a chain map from arbitrary
geometric chains.
-/

namespace Block6_1

open Block4_1
open GeometryGrammarV01

private theorem b62_corefree_support_mono {small large : List B62Vertex}
    (hlarge : b62CoreFreeTupleSupport large)
    (hsub : ∀ x, x ∈ small → x ∈ large) :
    b62CoreFreeTupleSupport small := by
  rcases hlarge with ⟨cell, order, hfree, hvertices⟩
  exact ⟨cell, order, hfree, fun x hx => hvertices x (hsub x hx)⟩

/-- Normalized C³ keys are canonical ordered tuples representing the same
core-free geometric vertex set; they need not equal B4's oriented Kuhn key. -/
def b62NormalizedCarrier3 (t : B62NormTetra) : Prop :=
  b62CoreFreeTupleSupport [t.1, t.2.1, t.2.2.1, t.2.2.2]

private theorem b62_triangle_sort_vertices_subset
    (a b c : B62Vertex) :
    ∀ x, x ∈ [(b62SortTriangle (a, b, c)).1,
      (b62SortTriangle (a, b, c)).2.1,
      (b62SortTriangle (a, b, c)).2.2] → x ∈ [a, b, c] := by
  intro x hx
  by_cases hab : b62NormVertexCode a ≤ b62NormVertexCode b
  · by_cases hbc : b62NormVertexCode b ≤ b62NormVertexCode c
    · simp [b62SortTriangle, hab, hbc] at hx
      rcases hx with rfl | rfl | rfl <;> simp
    · by_cases hac : b62NormVertexCode a ≤ b62NormVertexCode c
      · simp [b62SortTriangle, hab, hbc, hac] at hx
        rcases hx with rfl | rfl | rfl <;> simp
      · simp [b62SortTriangle, hab, hbc, hac] at hx
        rcases hx with rfl | rfl | rfl <;> simp
  · by_cases hac : b62NormVertexCode a ≤ b62NormVertexCode c
    · simp [b62SortTriangle, hab, hac] at hx
      rcases hx with rfl | rfl | rfl <;> simp
    · by_cases hbc : b62NormVertexCode b ≤ b62NormVertexCode c
      · simp [b62SortTriangle, hab, hac, hbc] at hx
        rcases hx with rfl | rfl | rfl <;> simp
      · simp [b62SortTriangle, hab, hac, hbc] at hx
        rcases hx with rfl | rfl | rfl <;> simp

/-- The triangle key emitted by normalization uses only vertices of its raw
triangle, so a supported raw triangle normalizes to the core-free carrier. -/
theorem b62_normalized_triangle_support
    (t : B62NormTriangle) (ht : b62RawCarrier2 t) :
    ∀ image ∈ b62NormalizeTriangleTerms t,
      b62RawCarrier2 image.2 := by
  rcases t with ⟨a, b, c⟩
  intro image himage
  rcases ht with ⟨cell, order, hfree, hvertices⟩
  have hsorted : b62CoreFreeTupleSupport
      [(b62SortTriangle (a, b, c)).1,
       (b62SortTriangle (a, b, c)).2.1,
       (b62SortTriangle (a, b, c)).2.2] :=
    b62_corefree_support_mono
      (⟨cell, order, hfree, hvertices⟩ : b62CoreFreeTupleSupport [a, b, c])
      (b62_triangle_sort_vertices_subset a b c)
  simp only [b62NormalizeTriangleTerms] at himage
  split at himage
  · simp at himage
  · simp only [List.mem_singleton] at himage
    subst image
    exact hsorted

/-- Edge normalization only reorders the two vertices of a supported edge. -/
theorem b62_normalized_edge_support
    (e : B62NormEdge) (he : b62RawCarrier1 e) :
    ∀ image ∈ b62NormalizeEdgeTerms e,
      b62RawCarrier1 image.2 := by
  rcases e with ⟨a, b⟩
  intro image himage
  by_cases hab : a = b
  · simp [b62NormalizeEdgeTerms, hab] at himage
  · by_cases hlt : b62NormVertexCode a < b62NormVertexCode b
    · simp [b62NormalizeEdgeTerms, hab, hlt] at himage
      subst image
      exact he
    · simp [b62NormalizeEdgeTerms, hab, hlt] at himage
      subst image
      apply b62_corefree_support_mono he
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx ⊢
      rcases hx with h | h
      · exact Or.inr h
      · exact Or.inl h

private theorem b62_sort_tetrahedron_vertices_subset
    (a b c d : B62Vertex) :
    ∀ x, x ∈ [(b62SortTetrahedron (a, b, c, d)).1,
      (b62SortTetrahedron (a, b, c, d)).2.1,
      (b62SortTetrahedron (a, b, c, d)).2.2.1,
      (b62SortTetrahedron (a, b, c, d)).2.2.2] → x ∈ [a, b, c, d] := by
  have pair_mem (x y z : B62Vertex)
      (hz : z ∈ [(b62CompareSwapVertices x y).1.1,
        (b62CompareSwapVertices x y).1.2]) : z ∈ [x, y] := by
    by_cases h : b62NormVertexCode x ≤ b62NormVertexCode y
    · simp [b62CompareSwapVertices, h] at hz ⊢
      exact hz
    · simp [b62CompareSwapVertices, h] at hz ⊢
      rcases hz with rfl | rfl <;> simp
  let ab := b62CompareSwapVertices a b
  let cd := b62CompareSwapVertices c d
  let ac := b62CompareSwapVertices ab.1.1 cd.1.1
  let bd := b62CompareSwapVertices ab.1.2 cd.1.2
  let bc := b62CompareSwapVertices bd.1.1 ac.1.2
  have hP (x : B62Vertex) (h : x ∈ [a, b]) : x ∈ [a, b, c, d] := by
    simp only [List.mem_cons, List.mem_singleton] at h ⊢
    rcases h with h | h | h
    · subst x; exact Or.inl rfl
    · subst x; exact Or.inr (Or.inl rfl)
    · simp at h
  have hab1 : ab.1.1 ∈ [a, b, c, d] := hP _ (pair_mem a b ab.1.1 (by simp [ab]))
  have hab2 : ab.1.2 ∈ [a, b, c, d] := hP _ (pair_mem a b ab.1.2 (by simp [ab]))
  have hcd1 : cd.1.1 ∈ [a, b, c, d] := by
    have hp := pair_mem c d cd.1.1 (by simp [cd])
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hp ⊢
    rcases hp with hp | hp
    · rw [hp]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [hp]; exact Or.inr (Or.inr (Or.inr rfl))
  have hcd2 : cd.1.2 ∈ [a, b, c, d] := by
    have hp := pair_mem c d cd.1.2 (by simp [cd])
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hp ⊢
    rcases hp with hp | hp
    · rw [hp]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [hp]; exact Or.inr (Or.inr (Or.inr rfl))
  have hac1 : ac.1.1 ∈ [a, b, c, d] := by
    have hp := pair_mem ab.1.1 cd.1.1 ac.1.1 (by simp [ac])
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hp ⊢
    rcases hp with hp | hp
    · rw [hp]; simpa using hab1
    · rw [hp]; simpa using hcd1
  have hac2 : ac.1.2 ∈ [a, b, c, d] := by
    have hp := pair_mem ab.1.1 cd.1.1 ac.1.2 (by simp [ac])
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hp ⊢
    rcases hp with hp | hp
    · rw [hp]; simpa using hab1
    · rw [hp]; simpa using hcd1
  have hbd1 : bd.1.1 ∈ [a, b, c, d] := by
    have hp := pair_mem ab.1.2 cd.1.2 bd.1.1 (by simp [bd])
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hp ⊢
    rcases hp with hp | hp
    · rw [hp]; simpa using hab2
    · rw [hp]; simpa using hcd2
  have hbd2 : bd.1.2 ∈ [a, b, c, d] := by
    have hp := pair_mem ab.1.2 cd.1.2 bd.1.2 (by simp [bd])
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hp ⊢
    rcases hp with hp | hp
    · rw [hp]; simpa using hab2
    · rw [hp]; simpa using hcd2
  have hbc1 : bc.1.1 ∈ [a, b, c, d] := by
    have hp := pair_mem bd.1.1 ac.1.2 bc.1.1 (by simp [bc])
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hp ⊢
    rcases hp with hp | hp
    · rw [hp]; simpa using hbd1
    · rw [hp]; simpa using hac2
  have hbc2 : bc.1.2 ∈ [a, b, c, d] := by
    have hp := pair_mem bd.1.1 ac.1.2 bc.1.2 (by simp [bc])
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hp ⊢
    rcases hp with hp | hp
    · rw [hp]; simpa using hbd1
    · rw [hp]; simpa using hac2
  intro x hx
  dsimp only [b62SortTetrahedron] at hx
  change x ∈ [ac.1.1, bc.1.1, bc.1.2, bd.1.2] at hx
  simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
  rcases hx with hx | hx | hx | hx
  · subst x; simpa using hac1
  · subst x; simpa using hbc1
  · subst x; simpa using hbc2
  · subst x; simpa using hbd2

/-- A normalized tetrahedron emitted from a core-free Kuhn tetrahedron has
all four vertices in that same punctured carrier. This is the support-level
correspondence; the degree-three carrier remains unoriented here. -/
theorem b62_normalized_tetrahedron_support
    (t : B62NormTetra) (ht : b62RawCarrier3 t) :
    ∀ image ∈ b62NormalizeTetrahedronTerms t,
      b62CoreFreeTupleSupport
        [image.2.1, image.2.2.1, image.2.2.2.1, image.2.2.2.2] := by
  rcases ht with ⟨cell, order, hfree, htEq⟩
  subst t
  let u := kuhnTetrahedron cell order
  have hfull : b62CoreFreeTupleSupport [u.v0, u.v1, u.v2, u.v3] := by
    refine ⟨cell, order, hfree, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with h | h | h | h
    · subst x; exact Or.inl rfl
    · subst x; exact Or.inr (Or.inl rfl)
    · subst x; exact Or.inr (Or.inr (Or.inl rfl))
    · subst x; exact Or.inr (Or.inr (Or.inr rfl))
  have hraw : b62CoreFreeTupleSupport
      [(globalTetrahedronVertices (cell, order)).1,
       (globalTetrahedronVertices (cell, order)).2.1,
       (globalTetrahedronVertices (cell, order)).2.2.1,
       (globalTetrahedronVertices (cell, order)).2.2.2] := by
    apply b62_corefree_support_mono hfull
    intro x hx
    dsimp [globalTetrahedronVertices, u] at hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx ⊢
    rcases hx with h | h | h | h
    · subst x; exact Or.inl rfl
    · subst x; exact Or.inr (Or.inl rfl)
    · subst x; exact Or.inr (Or.inr (Or.inl rfl))
    · subst x; exact Or.inr (Or.inr (Or.inr rfl))
  intro image himage
  simp only [b62NormalizeTetrahedronTerms] at himage
  split at himage
  · simp at himage
  · simp only [List.mem_singleton] at himage
    subst image
    exact b62_corefree_support_mono hraw
      (b62_sort_tetrahedron_vertices_subset
        (globalTetrahedronVertices (cell, order)).1
        (globalTetrahedronVertices (cell, order)).2.1
        (globalTetrahedronVertices (cell, order)).2.2.1
        (globalTetrahedronVertices (cell, order)).2.2.2)

/-- Linear extension of edge normalization preserves the raw carrier term by
term for any finite integer chain. Repeated output keys are retained in the
term list and are aggregated by B4's `chainCoefficient`. -/
theorem b62_normalized_edge_chain_support
    (c : IntegerChain B62NormEdge)
    (hc : ∀ term ∈ c.terms, b62RawCarrier1 term.2) :
    ∀ image ∈ (b62NormalizeEdgeChain c).terms, b62RawCarrier1 image.2 := by
  intro image himage
  simp only [b62NormalizeEdgeChain, List.mem_bind] at himage
  rcases himage with ⟨term, hterm, himages⟩
  simp only [List.mem_map] at himages
  rcases himages with ⟨normalized, hnormalized, heq⟩
  have hsupport := b62_normalized_edge_support term.2 (hc term hterm) normalized hnormalized
  have hkey := congrArg Prod.snd heq
  rw [hkey.symm]
  exact hsupport

/-- Linear extension of triangle normalization preserves the raw carrier and
shares its canonical tuple keys. `chainCoefficient` sums all such list terms. -/
theorem b62_normalized_triangle_chain_support
    (c : IntegerChain B62NormTriangle)
    (hc : ∀ term ∈ c.terms, b62RawCarrier2 term.2) :
    ∀ image ∈ (b62NormalizeTriangleChain c).terms, b62RawCarrier2 image.2 := by
  intro image himage
  simp only [b62NormalizeTriangleChain, List.mem_bind] at himage
  rcases himage with ⟨term, hterm, himages⟩
  simp only [List.mem_map] at himages
  rcases himages with ⟨normalized, hnormalized, heq⟩
  have hsupport := b62_normalized_triangle_support term.2 (hc term hterm) normalized hnormalized
  have hkey := congrArg Prod.snd heq
  rw [hkey.symm]
  exact hsupport

/-- Linear extension of tetrahedron normalization preserves the raw carrier;
the coefficient formula records aggregation at shared normalized keys. -/
theorem b62_normalized_tetrahedron_chain_support
    (c : IntegerChain B62NormTetra)
    (hc : ∀ term ∈ c.terms, b62RawCarrier3 term.2) :
    ∀ image ∈ (b62NormalizeTetrahedronChain c).terms,
      b62NormalizedCarrier3 image.2 := by
  intro image himage
  simp only [b62NormalizeTetrahedronChain, List.mem_bind] at himage
  rcases himage with ⟨term, hterm, himages⟩
  simp only [List.mem_map] at himages
  rcases himages with ⟨normalized, hnormalized, heq⟩
  have hsupport := b62_normalized_tetrahedron_support term.2 (hc term hterm) normalized hnormalized
  have hkey := congrArg Prod.snd heq
  rw [hkey.symm]
  exact hsupport

/-- Degree 1 boundary descent for an arbitrary finite edge chain. -/
private def b6CoeffTerms {α : Type} [DecidableEq α]
    (xs : List (Int × α)) (x : α) : Int :=
  xs.foldl (fun acc term => if term.2 = x then acc + term.1 else acc) 0

private theorem b6CoeffTerms_acc {α : Type} [DecidableEq α]
    (xs : List (Int × α)) (x : α) (init : Int) :
    xs.foldl (fun acc term => if term.2 = x then acc + term.1 else acc) init =
      init + b6CoeffTerms xs x := by
  induction xs generalizing init with
  | nil => simp [b6CoeffTerms]
  | cons term xs ih =>
    simp only [List.foldl_cons]
    by_cases h : term.2 = x
    · simp only [if_pos h, b6CoeffTerms, List.foldl_cons, if_pos h]
      rw [ih (init + term.1)]
      simp only [Int.zero_add]
      rw [ih term.1]
      omega
    · simp only [if_neg h, b6CoeffTerms, List.foldl_cons, if_neg h]
      rw [ih init, ih 0]
      omega

private theorem b6CoeffTerms_append {α : Type} [DecidableEq α]
    (xs ys : List (Int × α)) (x : α) :
    b6CoeffTerms (xs ++ ys) x = b6CoeffTerms xs x + b6CoeffTerms ys x := by
  change (xs ++ ys).foldl
      (fun acc term => if term.2 = x then acc + term.1 else acc) 0 =
    xs.foldl (fun acc term => if term.2 = x then acc + term.1 else acc) 0 +
      ys.foldl (fun acc term => if term.2 = x then acc + term.1 else acc) 0
  rw [List.foldl_append, b6CoeffTerms_acc]
  rfl

private theorem b6CoeffTerms_bind_congr {α β : Type} [DecidableEq β]
    (xs : List α) (f g : α → List (Int × β)) (x : β)
    (h : ∀ a ∈ xs, b6CoeffTerms (f a) x = b6CoeffTerms (g a) x) :
    b6CoeffTerms (xs.bind f) x = b6CoeffTerms (xs.bind g) x := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.bind_cons]
    rw [b6CoeffTerms_append, b6CoeffTerms_append]
    have ha := h a (by simp)
    have htail : ∀ b ∈ xs, b6CoeffTerms (f b) x = b6CoeffTerms (g b) x := by
      intro b hb
      exact h b (by simp [hb])
    rw [ha, ih htail]

private theorem b6CoeffTerms_scale_acc {α : Type} [DecidableEq α]
    (w : Int) (xs : List (Int × α)) (x : α) (init : Int) :
    (xs.map fun term => (w * term.1, term.2)).foldl
        (fun acc term => if term.2 = x then acc + term.1 else acc) (w * init) =
      w * xs.foldl (fun acc term => if term.2 = x then acc + term.1 else acc) init := by
  induction xs generalizing init with
  | nil => simp
  | cons term xs ih =>
    simp only [List.map_cons, List.foldl_cons]
    by_cases h : term.2 = x
    · simp only [if_pos h]
      rw [← Int.mul_add, ih]
    · simp only [if_neg h]
      exact ih init

private theorem b6CoeffTerms_scale {α : Type} [DecidableEq α]
    (w : Int) (xs : List (Int × α)) (x : α) :
    b6CoeffTerms (xs.map fun term => (w * term.1, term.2)) x =
      w * b6CoeffTerms xs x := by
  simpa [b6CoeffTerms] using b6CoeffTerms_scale_acc w xs x 0

private theorem b6_map_bind {α β γ : Type} (xs : List α)
    (f : α → List β) (g : β → γ) :
    (xs.bind f).map g = xs.bind fun a => (f a).map g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.bind_cons, List.map_append, ih]

private def b6ScaleChain {α : Type} (w : Int) (c : IntegerChain α) : IntegerChain α :=
  ⟨c.terms.map fun term => (w * term.1, term.2)⟩

private theorem b6_scale_bind_map {α β : Type} (w : Int)
    (xs : List (Int × α)) (f : α → List (Int × β)) :
    ((xs.bind fun term => (f term.2).map fun image =>
        (term.1 * image.1, image.2)).map fun out => (w * out.1, out.2)) =
      (xs.map fun term => (w * term.1, term.2)).bind fun term =>
        (f term.2).map fun image => (term.1 * image.1, image.2) := by
  induction xs with
  | nil => rfl
  | cons term xs ih =>
    simp [List.bind_cons, List.map_append, List.map_map, ih, Int.mul_assoc]

private theorem b6ScaleChain_coeff {α : Type} [DecidableEq α]
    (w : Int) (c : IntegerChain α) (x : α) :
    chainCoefficient (b6ScaleChain w c) x = w * chainCoefficient c x := by
  exact b6CoeffTerms_scale w c.terms x

private theorem b6Scale_boundary1 (w : Int) (c : IntegerChain B62NormEdge) :
    b6ScaleChain w (boundary1 c) = boundary1 (b6ScaleChain w c) := by
  cases c with
  | mk terms => exact congrArg IntegerChain.mk (b6_scale_bind_map w terms edgeBoundaryGenerator)

private theorem b6Scale_boundary2 (w : Int) (c : IntegerChain B62NormTriangle) :
    b6ScaleChain w (boundary2 c) = boundary2 (b6ScaleChain w c) := by
  cases c with
  | mk terms => exact congrArg IntegerChain.mk (b6_scale_bind_map w terms triangleBoundaryGenerator)

private theorem b6Scale_boundary3 (w : Int) (c : IntegerChain B62NormTetra) :
    b6ScaleChain w (boundary3 c) = boundary3 (b6ScaleChain w c) := by
  cases c with
  | mk terms => exact congrArg IntegerChain.mk (b6_scale_bind_map w terms tetraBoundaryGenerator)

private theorem b6Scale_normalizeEdge (w : Int) (c : IntegerChain B62NormEdge) :
    b6ScaleChain w (b62NormalizeEdgeChain c) =
      b62NormalizeEdgeChain (b6ScaleChain w c) := by
  cases c with
  | mk terms => exact congrArg IntegerChain.mk (b6_scale_bind_map w terms b62NormalizeEdgeTerms)

private theorem b6Scale_normalizeTriangle (w : Int) (c : IntegerChain B62NormTriangle) :
    b6ScaleChain w (b62NormalizeTriangleChain c) =
      b62NormalizeTriangleChain (b6ScaleChain w c) := by
  cases c with
  | mk terms => exact congrArg IntegerChain.mk (b6_scale_bind_map w terms b62NormalizeTriangleTerms)

private theorem b6Scale_normalizeTetrahedron (w : Int) (c : IntegerChain B62NormTetra) :
    b6ScaleChain w (b62NormalizeTetrahedronChain c) =
      b62NormalizeTetrahedronChain (b6ScaleChain w c) := by
  cases c with
  | mk terms => exact congrArg IntegerChain.mk (b6_scale_bind_map w terms b62NormalizeTetrahedronTerms)

private theorem b6_weighted_edge_generator_descent
    (w : Int) (e : B62NormEdge) (x : B62NormVertex) :
    chainCoefficient
        (boundary1 (b62NormalizeEdgeChain ⟨[(w, e)]⟩)) x =
      chainCoefficient (boundary1 ⟨[(w, e)]⟩) x := by
  rcases e with ⟨a, b⟩
  by_cases hdeg : a = b
  · subst b
    by_cases hax : a = x
    · simp [b62NormalizeEdgeChain, b62NormalizeEdgeTerms, boundary1,
        chainBoundary, chainCoefficient, edgeBoundaryGenerator, hax] <;> omega
    · simp [b62NormalizeEdgeChain, b62NormalizeEdgeTerms, boundary1,
        chainBoundary, chainCoefficient, edgeBoundaryGenerator, hax] <;> omega
  · by_cases hlt : b62NormVertexCode a < b62NormVertexCode b
    · simp [b62NormalizeEdgeChain, b62NormalizeEdgeTerms, boundary1,
        chainBoundary, chainCoefficient, hdeg, hlt] <;> omega
    · have hba : b62NormVertexCode b < b62NormVertexCode a := by
        have hne : b62NormVertexCode a ≠ b62NormVertexCode b := by
          intro heq
          exact hdeg (b62NormVertexCode_injective heq)
        omega
      simp [b62NormalizeEdgeChain, b62NormalizeEdgeTerms, boundary1,
        chainBoundary, chainCoefficient, edgeBoundaryGenerator, hdeg, hlt, hba]
      by_cases hax : a = x <;> by_cases hbx : b = x <;>
        simp [hax, hbx, edgeBoundaryGenerator] <;> omega

private def b6TriangleUnit (t : B62NormTriangle) : IntegerChain B62NormTriangle :=
  ⟨[(1, t)]⟩

private def b6TetrahedronUnit (t : B62NormTetra) : IntegerChain B62NormTetra :=
  ⟨[(1, t)]⟩

private theorem b6_weighted_triangle_generator_descent
    (w : Int) (t : B62NormTriangle) (e : B62NormEdge) :
    chainCoefficient
      (b62NormalizeEdgeChain (boundary2 (b62NormalizeTriangleChain ⟨[(w, t)]⟩))) e =
    chainCoefficient (b62NormalizeEdgeChain (boundary2 ⟨[(w, t)]⟩)) e := by
  let unit := b6TriangleUnit t
  have hw : (⟨[(w, t)]⟩ : IntegerChain B62NormTriangle) = b6ScaleChain w unit := by
    simp [unit, b6TriangleUnit, b6ScaleChain]
  have hleft : b62NormalizeEdgeChain
      (boundary2 (b62NormalizeTriangleChain ⟨[(w, t)]⟩)) =
      b6ScaleChain w
        (b62NormalizeEdgeChain (boundary2 (b62NormalizeTriangleChain unit))) := by
    rw [hw, ← b6Scale_normalizeTriangle, ← b6Scale_boundary2, ← b6Scale_normalizeEdge]
  have hright : b62NormalizeEdgeChain (boundary2 ⟨[(w, t)]⟩) =
      b6ScaleChain w (b62NormalizeEdgeChain (boundary2 unit)) := by
    rw [hw, ← b6Scale_boundary2, ← b6Scale_normalizeEdge]
  rw [hleft, hright, b6ScaleChain_coeff, b6ScaleChain_coeff]
  have hbase := b62_normalize_triangle_boundary t.1 t.2.1 t.2.2 e
  have hscaled := congrArg (fun z : Int => w * z) hbase.symm
  simpa [b6TriangleUnit, unit, b62NormalizeTriangleChain,
    b62NormalizeTriangle, b62NormalizeTriangleTerms] using hscaled

private theorem b6_weighted_tetrahedron_generator_descent
    (w : Int) (t : B62NormTetra) (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62NormalizeTetrahedronChain ⟨[(w, t)]⟩))) face =
    chainCoefficient (b62NormalizeTriangleChain (boundary3 ⟨[(w, t)]⟩)) face := by
  let unit := b6TetrahedronUnit t
  have hw : (⟨[(w, t)]⟩ : IntegerChain B62NormTetra) = b6ScaleChain w unit := by
    simp [unit, b6TetrahedronUnit, b6ScaleChain]
  have hleft : b62NormalizeTriangleChain
      (boundary3 (b62NormalizeTetrahedronChain ⟨[(w, t)]⟩)) =
      b6ScaleChain w
        (b62NormalizeTriangleChain (boundary3 (b62NormalizeTetrahedronChain unit))) := by
    rw [hw, ← b6Scale_normalizeTetrahedron, ← b6Scale_boundary3, ← b6Scale_normalizeTriangle]
  have hright : b62NormalizeTriangleChain (boundary3 ⟨[(w, t)]⟩) =
      b6ScaleChain w (b62NormalizeTriangleChain (boundary3 unit)) := by
    rw [hw, ← b6Scale_boundary3, ← b6Scale_normalizeTriangle]
  rw [hleft, hright, b6ScaleChain_coeff, b6ScaleChain_coeff]
  have hbase := b62_normalize_tetrahedron_boundary_obligation_holds t face
  have hscaled := congrArg (fun z : Int => w * z) hbase.symm
  simpa [b6TetrahedronUnit, unit, b62NormalizeTetrahedronChain,
    b62NormalizeTetrahedron, b62NormalizeTetrahedronTerms] using hscaled

theorem b62_normalize_edge_boundary_chain
    (c : IntegerChain B62NormEdge) (x : B62NormVertex) :
    chainCoefficient (boundary1 (b62NormalizeEdgeChain c)) x =
      chainCoefficient (boundary1 c) x := by
  have hleft : (boundary1 (b62NormalizeEdgeChain c)).terms =
      c.terms.bind fun term =>
        (boundary1 (b62NormalizeEdgeChain ⟨[term]⟩)).terms := by
    simp [b62NormalizeEdgeChain, boundary1, chainBoundary, List.bind_assoc,
      List.bind_map]
  have hright : (boundary1 c).terms =
      c.terms.bind fun term => (boundary1 ⟨[term]⟩).terms := by
    simp [boundary1, chainBoundary, List.bind_assoc, List.bind_map]
  rw [show chainCoefficient (boundary1 (b62NormalizeEdgeChain c)) x =
      b6CoeffTerms (boundary1 (b62NormalizeEdgeChain c)).terms x by rfl]
  rw [hleft]
  rw [show chainCoefficient (boundary1 c) x = b6CoeffTerms (boundary1 c).terms x by rfl]
  rw [hright]
  show b6CoeffTerms
      (c.terms.bind fun term =>
        (boundary1 (b62NormalizeEdgeChain ⟨[term]⟩)).terms) x =
    b6CoeffTerms (c.terms.bind fun term => (boundary1 ⟨[term]⟩).terms) x
  apply b6CoeffTerms_bind_congr
  intro term hterm
  exact b6_weighted_edge_generator_descent term.1 term.2 x

/-- Degree 2 boundary descent for an arbitrary finite triangle chain. -/
theorem b62_normalize_triangle_boundary_chain
    (c : IntegerChain B62NormTriangle) (e : B62NormEdge) :
    chainCoefficient
      (b62NormalizeEdgeChain (boundary2 (b62NormalizeTriangleChain c))) e =
    chainCoefficient (b62NormalizeEdgeChain (boundary2 c)) e := by
  have hleft :
      (b62NormalizeEdgeChain (boundary2 (b62NormalizeTriangleChain c))).terms =
        c.terms.bind fun term =>
          (b62NormalizeEdgeChain
            (boundary2 (b62NormalizeTriangleChain ⟨[term]⟩))).terms := by
    cases c with
    | mk terms =>
      simp [b62NormalizeEdgeChain, b62NormalizeTriangleChain, boundary2,
        chainBoundary, List.bind_assoc, List.map_bind, List.map_map]
  have hright : (b62NormalizeEdgeChain (boundary2 c)).terms =
      c.terms.bind fun term =>
        (b62NormalizeEdgeChain (boundary2 ⟨[term]⟩)).terms := by
    cases c with
    | mk terms =>
      simp [b62NormalizeEdgeChain, boundary2, chainBoundary,
        List.bind_assoc, List.map_bind, List.map_map]
  rw [show chainCoefficient
      (b62NormalizeEdgeChain (boundary2 (b62NormalizeTriangleChain c))) e =
      b6CoeffTerms
        (b62NormalizeEdgeChain (boundary2 (b62NormalizeTriangleChain c))).terms e by rfl]
  rw [show chainCoefficient (b62NormalizeEdgeChain (boundary2 c)) e =
      b6CoeffTerms (b62NormalizeEdgeChain (boundary2 c)).terms e by rfl]
  rw [hleft, hright]
  apply b6CoeffTerms_bind_congr
  intro term hterm
  exact b6_weighted_triangle_generator_descent term.1 term.2 e

/-- Degree 3 boundary descent for an arbitrary finite tetrahedron chain. -/
theorem b62_normalize_tetrahedron_boundary_chain
    (c : IntegerChain B62NormTetra) (face : B62NormTriangle) :
    chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62NormalizeTetrahedronChain c))) face =
    chainCoefficient (b62NormalizeTriangleChain (boundary3 c)) face := by
  have hleft :
      (b62NormalizeTriangleChain
        (boundary3 (b62NormalizeTetrahedronChain c))).terms =
        c.terms.bind fun term =>
          (b62NormalizeTriangleChain
            (boundary3 (b62NormalizeTetrahedronChain ⟨[term]⟩))).terms := by
    cases c with
    | mk terms =>
      simp [b62NormalizeTriangleChain, b62NormalizeTetrahedronChain, boundary3,
        chainBoundary, List.bind_assoc, List.map_bind, List.map_map]
  have hright : (b62NormalizeTriangleChain (boundary3 c)).terms =
      c.terms.bind fun term =>
        (b62NormalizeTriangleChain (boundary3 ⟨[term]⟩)).terms := by
    cases c with
    | mk terms =>
      simp [b62NormalizeTriangleChain, boundary3, chainBoundary,
        List.bind_assoc, List.map_bind, List.map_map]
  rw [show chainCoefficient
      (b62NormalizeTriangleChain (boundary3 (b62NormalizeTetrahedronChain c))) face =
      b6CoeffTerms
        (b62NormalizeTriangleChain (boundary3 (b62NormalizeTetrahedronChain c))).terms face by rfl]
  rw [show chainCoefficient (b62NormalizeTriangleChain (boundary3 c)) face =
      b6CoeffTerms (b62NormalizeTriangleChain (boundary3 c)).terms face by rfl]
  rw [hleft, hright]
  apply b6CoeffTerms_bind_congr
  intro term hterm
  exact b6_weighted_tetrahedron_generator_descent term.1 term.2 face

end Block6_1
