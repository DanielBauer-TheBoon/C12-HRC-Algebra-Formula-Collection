import Lean
import DiscretePrelude
import block_2_1.FiniteCarriers
import block_2_3.CubeInterface
import block_3_2.PathWalk
import block_3_3.VoxelShell
import block_3_4.Projection

namespace Block3_6

open Block2_3

/-- SPECIFIED: site-major integer numerator carrier for the 24-dimensional
fiber. The two coordinates at each of the twelve sites are kept explicit. -/
abbrev Fiber24 := (Fin 12 × Fin 2) → Int

/-- SPECIFIED: the integer-scaled internal metric `2G = [[2,-1],[-1,5]]`.
It is the exact numerator matrix; the corresponding rational metric is `G`. -/
def scaledG (a b : Fin 2) : Int :=
  if a.val = 0 then (if b.val = 0 then 2 else -1)
  else (if b.val = 0 then -1 else 5)

/-- SPECIFIED: `W_metric = I_12 ⊗ (2G)` as an exact integer entry function. -/
def WMetricEntry (i j : Fin 12) (a b : Fin 2) : Int :=
  if i = j then scaledG a b else 0

/-- SPECIFIED: exact sitewise bilinear form for the integer-scaled 24D metric. -/
def fiberMetric (x y : Fiber24) : Int :=
  sumFinInt 12 (fun i =>
    x (i, 0) * (2 * y (i, 0) - y (i, 1)) +
    x (i, 1) * (-y (i, 0) + 5 * y (i, 1)))

/-- PROVED: the internal scaled metric matrix is symmetric. -/
theorem scaledG_symmetric (a b : Fin 2) : scaledG a b = scaledG b a := by
  have ha : a.val = 0 ∨ a.val = 1 := by omega
  have hb : b.val = 0 ∨ b.val = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have ea : a = 0 := Fin.ext ha
    have eb : b = 0 := Fin.ext hb
    subst a; subst b; rfl
  · have ea : a = 0 := Fin.ext ha
    have eb : b = 1 := Fin.ext hb
    subst a; subst b; rfl
  · have ea : a = 1 := Fin.ext ha
    have eb : b = 0 := Fin.ext hb
    subst a; subst b; rfl
  · have ea : a = 1 := Fin.ext ha
    have eb : b = 1 := Fin.ext hb
    subst a; subst b; rfl

/-- PROVED: the 24D Kronecker metric is symmetric. -/
theorem WMetricEntry_symmetric (i j : Fin 12) (a b : Fin 2) :
    WMetricEntry i j a b = WMetricEntry j i b a := by
  unfold WMetricEntry
  by_cases h : i = j
  · rw [if_pos h, if_pos h.symm]
    exact scaledG_symmetric _ _
  · have hb : j ≠ i := Ne.symm h
    rw [if_neg h, if_neg hb]

/-- PROVED: summation over a finite carrier vanishes when every summand does. -/
theorem sumFinInt_of_pointwise_zero (n : Nat) (f : Fin n → Int)
    (h : ∀ i, f i = 0) : sumFinInt n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [sumFinInt, ih, h]

/-- PROVED: the exact B2.3 pairing is additive in its second state. -/
theorem innerProduct3_add_right {m n p : Nat}
    (f g h : Block2_3.PeriodicChain3 m n p) :
    Block2_3.innerProduct3 f (fun v => g v + h v) =
      Block2_3.innerProduct3 f g + Block2_3.innerProduct3 f h := by
  unfold Block2_3.innerProduct3
  simp only [Int.mul_add, sumFinInt_add]

/-- PROVED: scalar multiplication in the second state factors out of the
exact B2.3 pairing. -/
theorem innerProduct3_int_mul_right {m n p : Nat}
    (f g : Block2_3.PeriodicChain3 m n p) (c : Int) :
    Block2_3.innerProduct3 f (fun v => c * g v) =
      c * Block2_3.innerProduct3 f g := by
  unfold Block2_3.innerProduct3
  have hmul (i : Fin (m + 1)) (j : Fin (n + 1)) (k : Fin (p + 1)) :
      f (i, j, k) * (c * g (i, j, k)) =
        c * (f (i, j, k) * g (i, j, k)) := by
    calc
      _ = (f (i, j, k) * c) * g (i, j, k) :=
        (Int.mul_assoc (f (i,j,k)) c (g (i,j,k))).symm
      _ = (c * f (i, j, k)) * g (i, j, k) :=
        congrArg (fun z => z * g (i, j, k)) (Int.mul_comm _ _)
      _ = c * (f (i, j, k) * g (i, j, k)) :=
        Int.mul_assoc c (f (i,j,k)) (g (i,j,k))
  have hinner (j : Fin (n + 1)) (k : Fin (p + 1)) :
      sumFinInt (m + 1) (fun i => f (i,j,k) * (c * g (i,j,k))) =
        c * sumFinInt (m + 1) (fun i => f (i,j,k) * g (i,j,k)) := by
    calc
      _ = sumFinInt (m + 1) (fun i => c * (f (i,j,k) * g (i,j,k))) := by
        congr 1
        funext i
        exact hmul i j k
      _ = _ := sumFinInt_int_mul_left _ _ _
  have hmiddle (k : Fin (p + 1)) :
      sumFinInt (n + 1) (fun j => sumFinInt (m + 1)
          (fun i => f (i,j,k) * (c * g (i,j,k)))) =
        c * sumFinInt (n + 1) (fun j => sumFinInt (m + 1)
          (fun i => f (i,j,k) * g (i,j,k))) := by
    calc
      _ = sumFinInt (n + 1) (fun j => c * sumFinInt (m + 1)
          (fun i => f (i,j,k) * g (i,j,k))) := by
        congr 1
        funext j
        exact hinner j k
      _ = _ := sumFinInt_int_mul_left _ _ _
  calc
    _ = sumFinInt (p + 1) (fun k => c * sumFinInt (n + 1) (fun j =>
        sumFinInt (m + 1) (fun i => f (i,j,k) * g (i,j,k)))) := by
      congr 1
      funext k
      exact hmiddle k
    _ = _ := sumFinInt_int_mul_left _ _ _

/-- SPECIFIED: axial modes are the four sites `{0,3,6,9}` of the 12-ring. -/
def isAxialSite (i : Fin 12) : Prop := i.val % 3 = 0

def axialFlag (i : Fin 12) : Bool := if i.val % 3 = 0 then true else false

/-- SPECIFIED: the axial projector retains the four axial sites in both fiber
coordinates. -/
def P_ax (x : Fiber24) : Fiber24 := fun ia =>
  if axialFlag ia.1 then x ia else 0

/-- SPECIFIED: the reserve projector retains the other eight sites. -/
def P_res (x : Fiber24) : Fiber24 := fun ia =>
  if axialFlag ia.1 then 0 else x ia

/-- PROVED: the two typed projectors reconstruct every 24D state exactly. -/
theorem projector_reconstruction (x : Fiber24) :
    (fun ia => P_ax x ia + P_res x ia) = x := by
  funext ia
  by_cases h : axialFlag ia.1 = true <;> simp [P_ax, P_res, h]

/-- PROVED: axial projection is idempotent. -/
theorem P_ax_idempotent (x : Fiber24) : P_ax (P_ax x) = P_ax x := by
  funext ia
  by_cases h : axialFlag ia.1 = true <;> simp [P_ax, h]

/-- PROVED: reserve projection is idempotent. -/
theorem P_res_idempotent (x : Fiber24) : P_res (P_res x) = P_res x := by
  funext ia
  by_cases h : axialFlag ia.1 = true <;> simp [P_res, h]

/-- PROVED: the axial projection annihilates the reserve component. -/
theorem P_ax_after_P_res (x : Fiber24) : P_ax (P_res x) = fun _ => 0 := by
  funext ia
  by_cases h : axialFlag ia.1 = true <;> simp [P_ax, P_res, h]

/-- PROVED: the reserve projection annihilates the axial component. -/
theorem P_res_after_P_ax (x : Fiber24) : P_res (P_ax x) = fun _ => 0 := by
  funext ia
  by_cases h : axialFlag ia.1 = true <;> simp [P_ax, P_res, h]

/-- PROVED: the two components are orthogonal for the declared metric. -/
theorem projector_metric_orthogonal (x y : Fiber24) :
    fiberMetric (P_ax x) (P_res y) = 0 := by
  unfold fiberMetric
  apply sumFinInt_of_pointwise_zero
  intro i
  by_cases h : i.val % 3 = 0
  · simp [P_ax, P_res, axialFlag, h]
  · simp [P_ax, P_res, axialFlag, h]

/-- SPECIFIED: the `+3` pullback generating one Cayley step by `{±3}`. -/
def shiftPlus3 (x : Fiber24) : Fiber24 := fun ia =>
  x (⟨(ia.1.val + 3) % 12, Nat.mod_lt _ (by decide)⟩, ia.2)

/-- SPECIFIED: the inverse `-3` pullback on the 12-ring. -/
def shiftMinus3 (x : Fiber24) : Fiber24 := fun ia =>
  x (⟨(ia.1.val + 9) % 12, Nat.mod_lt _ (by decide)⟩, ia.2)

/-- PROVED: the executable axial membership flag is invariant under `+3`. -/
theorem axialFlag_shiftPlus3 (i : Fin 12) :
    axialFlag ⟨(i.val + 3) % 12, Nat.mod_lt _ (by decide)⟩ = axialFlag i := by
  unfold axialFlag
  by_cases h : i.val % 3 = 0
  · have hs : ((i.val + 3) % 12) % 3 = 0 := by omega
    simp [h, hs]
  · have hs : ((i.val + 3) % 12) % 3 ≠ 0 := by omega
    simp [h, hs]

/-- PROVED: the executable axial membership flag is invariant under `-3`. -/
theorem axialFlag_shiftMinus3 (i : Fin 12) :
    axialFlag ⟨(i.val + 9) % 12, Nat.mod_lt _ (by decide)⟩ = axialFlag i := by
  unfold axialFlag
  by_cases h : i.val % 3 = 0
  · have hs : ((i.val + 9) % 12) % 3 = 0 := by omega
    simp [h, hs]
  · have hs : ((i.val + 9) % 12) % 3 ≠ 0 := by omega
    simp [h, hs]

/-- PROVED: the reserve projection after a `+3` step of an axial state is zero. -/
theorem no_leakage_plus3 (x : Fiber24) : P_res (shiftPlus3 (P_ax x)) = fun _ => 0 := by
  funext ia
  by_cases h : axialFlag ia.1 = true
  · have hs : axialFlag ⟨(ia.1.val + 3) % 12, Nat.mod_lt _ (by decide)⟩ = true := by
      rw [axialFlag_shiftPlus3]
      exact h
    simp [P_res, shiftPlus3, P_ax, h, hs]
  · have hn : axialFlag ⟨(ia.1.val + 3) % 12, Nat.mod_lt _ (by decide)⟩ = false := by
      rw [axialFlag_shiftPlus3]
      cases hb : axialFlag ia.1 <;> simp_all
    simp [P_res, shiftPlus3, P_ax, h, hn]

/-- PROVED: the reserve projection after a `-3` step of an axial state is zero. -/
theorem no_leakage_minus3 (x : Fiber24) : P_res (shiftMinus3 (P_ax x)) = fun _ => 0 := by
  funext ia
  by_cases h : axialFlag ia.1 = true
  · have hs : axialFlag ⟨(ia.1.val + 9) % 12, Nat.mod_lt _ (by decide)⟩ = true := by
      rw [axialFlag_shiftMinus3]
      exact h
    simp [P_res, shiftMinus3, P_ax, h, hs]
  · have hn : axialFlag ⟨(ia.1.val + 9) % 12, Nat.mod_lt _ (by decide)⟩ = false := by
      rw [axialFlag_shiftMinus3]
      cases hb : axialFlag ia.1 <;> simp_all
    simp [P_res, shiftMinus3, P_ax, h, hn]

/-- SPECIFIED: encode the three Cayley orbits by residue and phase. -/
def orbitSite (r : Fin 3) (k : Fin 4) : Fin 12 :=
  ⟨(r.val + 3 * k.val) % 12, Nat.mod_lt _ (by decide)⟩

/-- SPECIFIED: read the orbit residue and phase of a site. -/
def orbitCode (i : Fin 12) : Fin 3 × Fin 4 :=
  (⟨i.val % 3, Nat.mod_lt _ (by decide)⟩,
   ⟨i.val / 3, by omega⟩)

/-- PROVED: orbit encoding and decoding are inverse; this yields three disjoint
four-element orbits, with no choice of representatives. -/
theorem orbitCode_orbitSite (r : Fin 3) (k : Fin 4) :
    orbitCode (orbitSite r k) = (r, k) := by
  apply Prod.ext
  · apply Fin.ext
    change (orbitSite r k).val % 3 = r.val
    simp [orbitSite]
    omega
  · apply Fin.ext
    change (orbitSite r k).val / 3 = k.val
    simp [orbitSite]
    omega

/-- PROVED: every site is recovered from its orbit residue and phase. -/
theorem orbitSite_orbitCode (i : Fin 12) : orbitSite (orbitCode i).1 (orbitCode i).2 = i := by
  apply Fin.ext
  have h := Nat.mod_add_div i.val 3
  simp only [orbitCode, orbitSite]
  rw [h, Nat.mod_eq_of_lt i.isLt]

/-- PROVED: the `+3` Cayley step advances the phase cyclically in each orbit. -/
theorem orbitSite_shiftPlus3 (r : Fin 3) (k : Fin 4) :
    (⟨((orbitSite r k).val + 3) % 12, Nat.mod_lt _ (by decide)⟩ : Fin 12) =
      orbitSite r (⟨(k.val + 1) % 4, Nat.mod_lt _ (by decide)⟩) := by
  apply Fin.ext
  simp [orbitSite]
  omega

/-- SPECIFIED: shell loading on the concrete `3×3×3` B3.3 cell grid. -/
def voxelShellMass (k : Nat) : Int :=
  sumFinInt 3 (fun i => sumFinInt 3 (fun j => sumFinInt 3 (fun l =>
    Block3_3.shellIndicator 3 3 3 k (i, j, l))))

/-- PROVED: the three concrete B3.3 shell loads are `1`, `7`, and `19`. -/
theorem voxelShellMass_examples :
    voxelShellMass 0 = 1 ∧ voxelShellMass 1 = 7 ∧ voxelShellMass 2 = 19 := by
  decide

/-- PROVED: shell loading is bilance-preserving on the complete `3×3×3` grid. -/
theorem voxelShellMass_balanced :
    voxelShellMass 0 + voxelShellMass 1 + voxelShellMass 2 = 27 := by
  decide

/-- SPECIFIED: anisotropic periodic 3D Laplacian on the B2.3 periodic vertex
carrier; each coordinate Laplacian receives its declared integer weight. -/
def anisotropicLaplacian (wx wy wz : Int)
    (f : PeriodicChain3 2 2 2) : PeriodicChain3 2 2 2 := fun v =>
  wx * Block2_3.laplacianX3 f v +
  wy * Block2_3.laplacianY3 f v +
  wz * Block2_3.laplacianZ3 f v

/-- SPECIFIED: anisotropic shell index with exact positive integer axis weights. -/
def anisotropicShellIndex (wx wy wz : Nat) (cell : CubeCell 3 3 3) : Nat :=
  max (wx * cell.1.val) (max (wy * cell.2.1.val) (wz * cell.2.2.val))

/-- SPECIFIED: exact anisotropic scaling of B3.4's direction code, retaining
the common positive denominator while applying integer axis weights. -/
def anisotropicProjectionCode (wx wy wz : Nat)
    (u : Block3_4.ScaleDirectionCode) : Block3_4.ScaleDirectionCode where
  xNumerator := (wx : Int) * u.xNumerator
  yNumerator := (wy : Int) * u.yNumerator
  zNumerator := (wz : Int) * u.zNumerator
  denominator := u.denominator

/-- PROVED: anisotropic scale weighting retains B3.4's exact common denominator. -/
theorem anisotropicProjectionCode_denominator (wx wy wz : Nat)
    (u : Block3_4.ScaleDirectionCode) :
    (anisotropicProjectionCode wx wy wz u).denominator = u.denominator := rfl

/-- PROVED: concrete anisotropic shell radii use the exact weights `(1,2,3)`. -/
theorem anisotropic_shell_examples :
    anisotropicShellIndex 1 2 3 ((0 : Fin 3), (1 : Fin 3), (1 : Fin 3)) = 3 ∧
    anisotropicShellIndex 1 2 3 ((2 : Fin 3), (0 : Fin 3), (1 : Fin 3)) = 3 := by
  decide

/-- SPECIFIED: the weighted anisotropic form built from the three exact B2.3
coordinate Laplacians. Its symmetry is proved immediately below. -/
def anisotropicLaplacianForm (wx wy wz : Int)
    (f g : PeriodicChain3 2 2 2) : Int :=
  wx * Block2_3.innerProduct3 f (Block2_3.laplacianX3 g) +
  wy * Block2_3.innerProduct3 f (Block2_3.laplacianY3 g) +
  wz * Block2_3.innerProduct3 f (Block2_3.laplacianZ3 g)

/-- PROVED: the weighted anisotropic Laplace form is symmetric for all exact
integer axis weights, using the B2.3 coordinatewise self-adjointness results. -/
theorem anisotropic_laplacian_form_symmetric (wx wy wz : Int)
    (f g : PeriodicChain3 2 2 2) :
    anisotropicLaplacianForm wx wy wz f g =
      anisotropicLaplacianForm wx wy wz g f := by
  have hx : Block2_3.innerProduct3 f (Block2_3.laplacianX3 g) =
      Block2_3.innerProduct3 g (Block2_3.laplacianX3 f) := by
    calc
      _ = Block2_3.innerProduct3 (Block2_3.laplacianX3 f) g :=
        Block2_3.innerProduct3_lapX_symmetric f g
      _ = Block2_3.innerProduct3 g (Block2_3.laplacianX3 f) :=
        Block2_3.innerProduct3_comm _ _
  have hy : Block2_3.innerProduct3 f (Block2_3.laplacianY3 g) =
      Block2_3.innerProduct3 g (Block2_3.laplacianY3 f) := by
    calc
      _ = Block2_3.innerProduct3 (Block2_3.laplacianY3 f) g :=
        Block2_3.innerProduct3_lapY_symmetric f g
      _ = Block2_3.innerProduct3 g (Block2_3.laplacianY3 f) :=
        Block2_3.innerProduct3_comm _ _
  have hz : Block2_3.innerProduct3 f (Block2_3.laplacianZ3 g) =
      Block2_3.innerProduct3 g (Block2_3.laplacianZ3 f) := by
    calc
      _ = Block2_3.innerProduct3 (Block2_3.laplacianZ3 f) g :=
        Block2_3.innerProduct3_lapZ_symmetric f g
      _ = Block2_3.innerProduct3 g (Block2_3.laplacianZ3 f) :=
        Block2_3.innerProduct3_comm _ _
  unfold anisotropicLaplacianForm
  rw [hx, hy, hz]

/-- PROVED: the concrete anisotropic `(1,2,3)` Laplace form is symmetric. -/
theorem anisotropic_laplacian_form_123_symmetric (f g : PeriodicChain3 2 2 2) :
    anisotropicLaplacianForm 1 2 3 f g = anisotropicLaplacianForm 1 2 3 g f :=
  anisotropic_laplacian_form_symmetric 1 2 3 f g

/-- PROVED: the weighted form is exactly the pairing of the B2.3 anisotropic
operator with its right-hand state. -/
theorem anisotropic_operator_pairing (wx wy wz : Int)
    (f g : PeriodicChain3 2 2 2) :
    Block2_3.innerProduct3 f (anisotropicLaplacian wx wy wz g) =
      anisotropicLaplacianForm wx wy wz f g := by
  unfold anisotropicLaplacian anisotropicLaplacianForm
  rw [innerProduct3_add_right, innerProduct3_add_right]
  rw [innerProduct3_int_mul_right, innerProduct3_int_mul_right,
    innerProduct3_int_mul_right]

/-- PROVED: the anisotropic 3D Laplacian operator is self-adjoint in the exact
B2.3 finite integer pairing. -/
theorem anisotropic_laplacian_symmetric (wx wy wz : Int)
    (f g : PeriodicChain3 2 2 2) :
    Block2_3.innerProduct3 f (anisotropicLaplacian wx wy wz g) =
      Block2_3.innerProduct3 (anisotropicLaplacian wx wy wz f) g := by
  calc
    _ = anisotropicLaplacianForm wx wy wz f g := anisotropic_operator_pairing wx wy wz f g
    _ = anisotropicLaplacianForm wx wy wz g f :=
      anisotropic_laplacian_form_symmetric wx wy wz f g
    _ = Block2_3.innerProduct3 g (anisotropicLaplacian wx wy wz f) :=
      (anisotropic_operator_pairing wx wy wz g f).symm
    _ = _ := Block2_3.innerProduct3_comm _ _

/-- PROVED: the anisotropic Laplacian preserves the constant null mode. -/
theorem anisotropic_laplacian_constant_zero (wx wy wz c : Int) :
    anisotropicLaplacian wx wy wz (fun _ => c) = fun _ => 0 := by
  funext _
  simp [anisotropicLaplacian, Block2_3.laplacianX3, Block2_3.laplacianY3,
    Block2_3.laplacianZ3, Block2_3.shiftX3, Block2_3.shiftX3Inv,
    Block2_3.shiftY3, Block2_3.shiftY3Inv, Block2_3.shiftZ3,
    Block2_3.shiftZ3Inv]

/-- PROVED: the concrete anisotropic `(1,2,3)` operator has the constant null mode. -/
theorem anisotropic_laplacian_123_constant_zero (c : Int) :
    anisotropicLaplacian 1 2 3 (fun _ => c) = fun _ => 0 :=
  anisotropic_laplacian_constant_zero 1 2 3 c

/-- SPECIFIED: exact Dirac point mass on the 12-site ring. -/
def dirac12 (p : Fin 12) : Fin 12 → Int := fun i => if i = p then 1 else 0

/-- PROVED: a Dirac point mass has total mass one. -/
theorem dirac12_mass (p : Fin 12) : sumFinInt 12 (dirac12 p) = 1 := by
  simpa [dirac12] using sumFinInt_singleton 12 p (fun _ => 1)

/-- SPECIFIED: the uniform unit site-load on the 12-ring. -/
def uniform12 : Fin 12 → Int := fun _ => 1

/-- PROVED: the uniform load has exact total mass twelve. -/
theorem uniform12_mass : sumFinInt 12 uniform12 = 12 := by
  simpa [uniform12] using sumFinInt_const 12 1

/-- SPECIFIED: oriented transport divergence for a flux on the 12-ring. -/
def transportDivergence12 (flux : Fin 12 → Int) (i : Fin 12) : Int :=
  flux (finPredMod 11 i) - flux i

/-- PROVED: transport divergence is globally balanced: total inflow equals
total outflow, for every integer-valued edge flux. -/
theorem transportDivergence12_balanced (flux : Fin 12 → Int) :
    sumFinInt 12 (transportDivergence12 flux) = 0 := by
  unfold transportDivergence12
  rw [sumFinInt_sub, sumFinInt_finPredMod_shift 11]
  exact Int.sub_self _

/-- SPECIFIED: cube graph vertices, with coordinates in `{0,1}`. -/
abbrev CubeVertex := Fin 2 × Fin 2 × Fin 2

/-- SPECIFIED: the one-skeleton adjacency relation of a combinatorial cube. -/
def cubeAdjacent (a b : CubeVertex) : Prop :=
  (a.1 ≠ b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 = b.2.2) ∨
  (a.1 = b.1 ∧ a.2.1 ≠ b.2.1 ∧ a.2.2 = b.2.2) ∨
  (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 ≠ b.2.2)

/-- PROVED: cube adjacency is symmetric. -/
theorem cubeAdjacent_symmetric {a b : CubeVertex} (h : cubeAdjacent a b) : cubeAdjacent b a := by
  rcases h with h | h | h
  · exact Or.inl ⟨Ne.symm h.1, h.2.1.symm, h.2.2.symm⟩
  · exact Or.inr (Or.inl ⟨h.1.symm, Ne.symm h.2.1, h.2.2.symm⟩)
  · exact Or.inr (Or.inr ⟨h.1.symm, h.2.1.symm, Ne.symm h.2.2⟩)

/-- SPECIFIED: octahedron vertices are a signed choice of one of three axes. -/
abbrev OctahedronVertex := Fin 3 × Fin 2

/-- SPECIFIED: octahedron one-skeleton adjacency joins distinct axes; the two
vertices on one axis are opposite and are not adjacent. -/
def octahedronAdjacent (a b : OctahedronVertex) : Prop := a.1 ≠ b.1

/-- PROVED: octahedron adjacency is symmetric. -/
theorem octahedronAdjacent_symmetric {a b : OctahedronVertex}
    (h : octahedronAdjacent a b) : octahedronAdjacent b a := Ne.symm h

/-- SPECIFIED: a finite identity carrier used to instantiate B3.2's typed
directed graph interface without a finite-type library. -/
def identityFiniteCarrier (n : Nat) : Block3_2.FiniteCarrier (Fin n) where
  size := n
  encode := id
  decode := id
  decode_encode := by intro x; rfl
  encode_decode := by intro x; rfl

/-- SPECIFIED: toggle one binary coordinate in the integer address of a cube
vertex. This is the standard Hamming-neighbor action on eight vertices. -/
def toggleCubeCoordinate (v : Fin 8) (axis : Fin 3) : Fin 8 :=
  match axis.val with
  | 0 => if h : v.val % 2 = 0 then ⟨v.val + 1, by omega⟩ else ⟨v.val - 1, by omega⟩
  | 1 => if h : v.val % 4 < 2 then ⟨v.val + 2, by omega⟩ else ⟨v.val - 2, by omega⟩
  | _ => if h : v.val < 4 then ⟨v.val + 4, by omega⟩ else ⟨v.val - 4, by omega⟩

/-- SPECIFIED: cube graph with eight vertices and three outgoing oriented edge
labels at each vertex, for 24 directed edges in total. -/
def cubeGraph : Block3_2.DirectedGraph (Fin 8) (Fin 24) where
  vertices := identityFiniteCarrier 8
  edges := identityFiniteCarrier 24
  source e := ⟨e.val / 3, by omega⟩
  target e := toggleCubeCoordinate ⟨e.val / 3, by omega⟩
    ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩

/-- PROVED: the concrete cube instance has eight vertices and 24 directed
edge addresses, corresponding to twelve undirected edges. -/
theorem cubeGraph_counts : cubeGraph.vertices.size = 8 ∧ cubeGraph.edges.size = 24 := by
  decide

/-- SPECIFIED: octahedron graph with six signed-axis vertices. Each directed
edge selects one of the four vertices on the other two axes. -/
def octahedronGraph : Block3_2.DirectedGraph (Fin 6) (Fin 24) where
  vertices := identityFiniteCarrier 6
  edges := identityFiniteCarrier 24
  source e := ⟨e.val / 4, by omega⟩
  target e :=
    let v := e.val / 4
    let sourceAxis := v / 2
    let slot := e.val % 4
    let nextAxis := if slot / 2 = 0 then (sourceAxis + 1) % 3 else (sourceAxis + 2) % 3
    ⟨2 * nextAxis + slot % 2, by
      have hnext : (if e.val % 4 / 2 = 0 then (e.val / 4 / 2 + 1) % 3
          else (e.val / 4 / 2 + 2) % 3) < 3 := by
        by_cases h : e.val % 4 / 2 = 0 <;> simp [h] <;> exact Nat.mod_lt _ (by decide)
      have hsign : e.val % 4 % 2 < 2 := Nat.mod_lt (e.val % 4) (by decide)
      change 2 * (if e.val % 4 / 2 = 0 then (e.val / 4 / 2 + 1) % 3
          else (e.val / 4 / 2 + 2) % 3) + e.val % 4 % 2 < 6
      omega⟩

/-- PROVED: the octahedron instance has six vertices and 24 directed edge
addresses, corresponding to twelve undirected edges. -/
theorem octahedronGraph_counts :
    octahedronGraph.vertices.size = 6 ∧ octahedronGraph.edges.size = 24 := by
  decide

/-- SPECIFIED: the 12-fold symmetric edge complex is the B3.2 directed 12-ring
with each undirected edge represented by its forward orientation. -/
def twelveFoldEdgeComplex := Block3_2.ring12Graph

/-- PROVED: the registered edge complex has exactly twelve edge labels. -/
theorem twelveFoldEdgeComplex_edge_count :
    twelveFoldEdgeComplex.edges.size = 12 := rfl

end Block3_6
