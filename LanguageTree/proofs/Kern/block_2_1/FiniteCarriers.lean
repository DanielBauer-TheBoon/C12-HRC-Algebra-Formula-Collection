import GEO_BaseBridge
import DiscretePrelude

namespace Block2_1

/-- SPECIFIED: vertices of the open path with `n` edges. -/
abbrev PathVertex (n : Nat) := Fin (n + 1)

/-- SPECIFIED: oriented edges of the open path with `n` edges. -/
abbrev PathEdge (n : Nat) := Fin n

/-- SPECIFIED: integer-valued node coordinates on the open path. -/
abbrev PathState (n : Nat) := PathVertex n → Int

/-- SPECIFIED: integer-valued edge coordinates on the open path. -/
abbrev PathEdgeState (n : Nat) := PathEdge n → Int

/-- SPECIFIED: the source endpoint of edge `e` is indexed by `e`. -/
def pathSource {n : Nat} (e : PathEdge n) : PathVertex n := e.castSucc

/-- SPECIFIED: the target endpoint of edge `e` is indexed by `e + 1`. -/
def pathTarget {n : Nat} (e : PathEdge n) : PathVertex n := e.succ

/-- SPECIFIED: undirected path adjacency is witnessed by one oriented edge. -/
def pathAdjacent {n : Nat} (u v : PathVertex n) : Prop :=
  ∃ e : PathEdge n,
    (pathSource e = u ∧ pathTarget e = v) ∨
    (pathSource e = v ∧ pathTarget e = u)

/-- PROVED: the source endpoint uniquely identifies an open-path edge address. -/
theorem pathSource_injective {n : Nat} (e f : PathEdge n)
    (h : pathSource e = pathSource f) : e = f := by
  apply Fin.ext
  simpa [pathSource] using congrArg Fin.val h

/-- PROVED: the target endpoint uniquely identifies an open-path edge address. -/
theorem pathTarget_injective {n : Nat} (e f : PathEdge n)
    (h : pathTarget e = pathTarget f) : e = f := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp [pathTarget] at hv
  omega

/-- SPECIFIED: successor on the closed 12-cycle, with wraparound modulo 12. -/
def cycleSucc (i : Fin 12) : Fin 12 :=
  ⟨(i.val + 1) % 12, Nat.mod_lt _ (by decide)⟩

/-- SPECIFIED: predecessor on the closed 12-cycle, with wraparound modulo 12. -/
def cyclePred (i : Fin 12) : Fin 12 :=
  ⟨(i.val + 11) % 12, Nat.mod_lt _ (by decide)⟩

/-- SPECIFIED: undirected cycle adjacency in either orientation. -/
def cycleAdjacent (i j : Fin 12) : Prop :=
  cycleSucc i = j ∨ cycleSucc j = i

/-- SPECIFIED: integer-valued node coordinates on the 12-cycle. -/
abbrev CycleState := Fin 12 → Int

/-- SPECIFIED: integer-valued edge coordinates on the 12-cycle. -/
abbrev CycleEdgeState := Fin 12 → Int

/-- SPECIFIED: path difference follows the registered edge orientation. -/
def pathDifference {n : Nat} (x : PathState n) (e : PathEdge n) : Int :=
  x (pathTarget e) - x (pathSource e)

/-- SPECIFIED: cycle difference follows the registered forward orientation. -/
def cycleDifference (x : CycleState) (e : Fin 12) : Int :=
  x (cycleSucc e) - x e

/-- SPECIFIED: pullback shift using the forward cyclic successor. -/
def cycleShift (x : CycleState) : CycleState :=
  fun i => x (cycleSucc i)

/-- SPECIFIED: inverse-direction pullback shift using the cyclic predecessor. -/
def cycleShiftInv (x : CycleState) : CycleState :=
  fun i => x (cyclePred i)

/-- SPECIFIED: iterate the successor pullback `n` times. -/
def cycleShiftIter : Nat → CycleState → CycleState
  | 0, x => x
  | n + 1, x => cycleShift (cycleShiftIter n x)

/-- SPECIFIED: iterate the successor on ring indices. -/
def cycleSuccIter : Nat → Fin 12 → Fin 12
  | 0, i => i
  | n + 1, i => cycleSucc (cycleSuccIter n i)

/-- PROVED: finite iteration commutes with one additional successor. -/
theorem cycleSuccIter_succ_commute (n : Nat) (i : Fin 12) :
    cycleSuccIter n (cycleSucc i) = cycleSucc (cycleSuccIter n i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cycleSuccIter, ih]

/-- PROVED: the value of an iterated ring successor is addition modulo 12.
The recorded Lean axiom dependencies are `propext` and `Quot.sound`. -/
theorem cycleSuccIter_val (n : Nat) (i : Fin 12) :
    (cycleSuccIter n i).val = (i.val + n) % 12 := by
  induction n with
  | zero =>
      change i.val = i.val % 12
      exact (Nat.mod_eq_of_lt i.isLt).symm
  | succ n ih =>
      simp [cycleSuccIter, cycleSucc, ih, Nat.add_mod, Nat.mod_mod]
      omega

/-- PROVED: the coordinate formula for the iterated pullback shift.
The recorded Lean axiom dependency is `propext`. -/
theorem cycleShiftIter_eval (x : CycleState) (n : Nat) :
    ∀ i : Fin 12, cycleShiftIter n x i = x (cycleSuccIter n i) := by
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
      intro i
      change cycleShiftIter n x (cycleSucc i) =
        x (cycleSuccIter (n + 1) i)
      rw [ih, cycleSuccIter]
      exact congrArg x (cycleSuccIter_succ_commute n i)

/-- SPECIFIED: path Laplacian `DᵀD`, incoming differences minus outgoing ones.
For `n = 0` the edge sums are empty, so the singleton Laplacian is zero. -/
def pathLaplacian {n : Nat} (x : PathState n) (v : PathVertex n) : Int :=
  sumFinInt n (fun e => if pathTarget e = v then pathDifference x e else 0) -
  sumFinInt n (fun e => if pathSource e = v then pathDifference x e else 0)

/-- SPECIFIED: cycle Laplacian `DᵀD`, incoming difference minus outgoing one. -/
def cycleLaplacian (x : CycleState) (i : Fin 12) : Int :=
  cycleDifference x (cyclePred i) - cycleDifference x i

/-- PROVED: the registered predecessor is a left inverse of the successor.
The recorded Lean axiom dependencies are `propext` and `Quot.sound`. -/
theorem cyclePred_cycleSucc (i : Fin 12) :
    cyclePred (cycleSucc i) = i := by
  apply Fin.ext
  simp [cyclePred, cycleSucc]
  omega

/-- PROVED: the successor is a right inverse of the registered predecessor.
The recorded Lean axiom dependencies are `propext` and `Quot.sound`. -/
theorem cycleSucc_cyclePred (i : Fin 12) :
    cycleSucc (cyclePred i) = i := by
  apply Fin.ext
  simp [cyclePred, cycleSucc]
  omega

/-- PROVED: successor is a bijection on the ring's finite vertex addresses. -/
theorem cycleSucc_bijective : IsBijective cycleSucc :=
  isBijective_of_twoSidedInverse cyclePred_cycleSucc cycleSucc_cyclePred

/-- PROVED: predecessor pullback cancels successor pullback.
The recorded Lean axiom dependencies are `propext` and `Quot.sound`. -/
theorem cycleShiftInv_cycleShift (x : CycleState) :
    cycleShiftInv (cycleShift x) = x := by
  funext i
  simp [cycleShiftInv, cycleShift, cyclePred_cycleSucc, cycleSucc_cyclePred]

/-- PROVED: successor pullback cancels predecessor pullback.
The recorded Lean axiom dependencies are `propext` and `Quot.sound`. -/
theorem cycleShift_cycleShiftInv (x : CycleState) :
    cycleShift (cycleShiftInv x) = x := by
  funext i
  simp [cycleShiftInv, cycleShift, cyclePred_cycleSucc, cycleSucc_cyclePred]

/-- PROVED: the cycle shift is injective and surjective on `CycleState`.
The recorded Lean axiom dependencies are `propext` and `Quot.sound`. -/
theorem cycleShift_bijective :
    (∀ x y : CycleState, cycleShift x = cycleShift y → x = y) ∧
    (∀ y : CycleState, ∃ x : CycleState, cycleShift x = y) := by
  constructor
  · intro x y h
    have hh := congrArg cycleShiftInv h
    rw [cycleShiftInv_cycleShift, cycleShiftInv_cycleShift] at hh
    exact hh
  · intro y
    refine ⟨cycleShiftInv y, ?_⟩
    exact cycleShift_cycleShiftInv y

/-- PROVED: twelve successive pullback shifts restore every state.
The recorded Lean axiom dependencies are `propext` and `Quot.sound`. -/
theorem cycleShift_period_12 (x : CycleState) :
    cycleShiftIter 12 x = x := by
  funext i
  rw [cycleShiftIter_eval]
  apply congrArg x
  apply Fin.ext
  simp [cycleSuccIter, cycleSucc]
  omega

/-- PROVED: the cycle Laplacian has the two-neighbor formula.
The recorded Lean axiom dependencies are `propext` and `Quot.sound`. -/
theorem cycleLaplacian_formula (x : CycleState) (i : Fin 12) :
    cycleLaplacian x i = x i + x i - x (cyclePred i) - x (cycleSucc i) := by
  simp [cycleLaplacian, cycleDifference, cycleSucc_cyclePred]
  omega

/-- PROVED: every constant cycle state is annihilated by the ring Laplacian.
The recorded Lean axiom dependency is `propext`. -/
theorem cycleLaplacian_constant_zero (c : Int) (i : Fin 12) :
    cycleLaplacian (fun _ => c) i = 0 := by
  simp [cycleLaplacian, cycleDifference]

/-- PROVED: the cycle Laplacian commutes with the cyclic pullback shift.
The recorded Lean axiom dependencies are `propext` and `Quot.sound`. -/
theorem cycleLaplacian_shift_commutes (x : CycleState) (i : Fin 12) :
    cycleLaplacian (cycleShift x) i = cycleShift (cycleLaplacian x) i := by
  simp [cycleLaplacian, cycleDifference, cycleShift, cyclePred_cycleSucc, cycleSucc_cyclePred]

/-- PROVED: the open-path oriented differences telescope to endpoint difference.
The recorded Lean axiom dependencies are `propext` and `Quot.sound`. -/
theorem pathDifference_sum (n : Nat) (x : PathState n) :
    sumFinInt n (fun e => pathDifference x e) =
      x (Fin.last n) - x 0 := by
  induction n with
  | zero =>
      have hz : Fin.last 0 = (0 : PathVertex 0) := by
        apply Fin.ext
        rfl
      simp [sumFinInt, hz]
  | succ n ih =>
      have hsum :
          sumFinInt n (fun e => pathDifference x e.castSucc) =
            x (Fin.last n).castSucc - x 0 := by
        simpa [pathDifference, pathSource, pathTarget] using
          (ih (fun v => x v.castSucc))
      simp only [sumFinInt]
      rw [hsum]
      simp [pathDifference, pathSource, pathTarget]
      omega

/-- PROVED: the oriented cycle differences sum to zero.
Axiom dependencies: `propext`, `Quot.sound`. -/
theorem cycleDifference_sum_zero (x : CycleState) :
    sumFinInt 12 (fun e => cycleDifference x e) = 0 := by
  change sumFinInt 12 (fun e => x (finSuccMod 11 e) - x e) = 0
  have hshift := sumFinInt_finSuccMod_shift 11 x
  have hsub := sumFinInt_sub 12 (fun e => x (finSuccMod 11 e)) x
  rw [hshift] at hsub
  simpa using hsub

/-- PROVED: the ring Laplacian kernel consists exactly of constant states.
The recorded Lean axiom dependencies are `propext` and `Quot.sound`. -/
theorem cycleLaplacian_zero_implies_constant (x : CycleState)
    (h : ∀ i : Fin 12, cycleLaplacian x i = 0) :
    ∀ i j : Fin 12, x i = x j := by
  have hdiff : ∀ i : Fin 12,
      cycleDifference x (cycleSucc i) = cycleDifference x i := by
    intro i
    have hk := h (cycleSucc i)
    rw [cycleLaplacian_formula, cyclePred_cycleSucc] at hk
    simp only [cycleDifference]
    omega
  have hdiff_zero : ∀ i : Fin 12, cycleDifference x i = 0 := by
    have hiter : ∀ i : Fin 12, cycleSuccIter i.val 0 = i := by
      intro i
      apply Fin.ext
      rw [cycleSuccIter_val]
      simp only [Fin.val_zero, Nat.zero_add]
      exact Nat.mod_eq_of_lt i.isLt
    have horbit : ∀ n : Nat, cycleDifference x (cycleSuccIter n 0) =
        cycleDifference x 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [cycleSuccIter]
          exact (hdiff (cycleSuccIter n 0)).trans ih
    have hsum : sumFinInt 12 (fun i => cycleDifference x i) =
        sumFinInt 12 (fun _ => cycleDifference x 0) := by
      apply congrArg (sumFinInt 12)
      funext i
      rw [← hiter i, horbit]
    rw [cycleDifference_sum_zero, sumFinInt_const] at hsum
    have hbase : cycleDifference x 0 = 0 := by omega
    intro i
    rw [← hiter i, horbit i.val, hbase]
  have hadj : ∀ i : Fin 12, x (cycleSucc i) = x i := by
    intro i
    have hd := hdiff_zero i
    dsimp [cycleDifference] at hd
    omega
  have horbit : ∀ n : Nat, x (cycleSuccIter n 0) = x 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [cycleSuccIter]
        exact (hadj (cycleSuccIter n 0)).trans ih
  intro i j
  have hi : cycleSuccIter i.val 0 = i := by
    apply Fin.ext
    rw [cycleSuccIter_val]
    simp only [Fin.val_zero, Nat.zero_add]
    exact Nat.mod_eq_of_lt i.isLt
  have hj : cycleSuccIter j.val 0 = j := by
    apply Fin.ext
    rw [cycleSuccIter_val]
    simp only [Fin.val_zero, Nat.zero_add]
    exact Nat.mod_eq_of_lt j.isLt
  rw [← hi, ← hj, horbit i.val, horbit j.val]

/-- PROVED: the ring Laplacian kernel is precisely the constant functions.
The recorded Lean axiom dependencies are `propext` and `Quot.sound`. -/
theorem cycleLaplacian_kernel_iff_constant (x : CycleState) :
    (∀ i : Fin 12, cycleLaplacian x i = 0) ↔ ∃ c : Int, ∀ i : Fin 12, x i = c := by
  constructor
  · intro h
    refine ⟨x 0, ?_⟩
    intro i
    exact (cycleLaplacian_zero_implies_constant x h i 0)
  · rintro ⟨c, hc⟩ i
    have hx : x = (fun _ : Fin 12 => c) := by
      funext j
      exact hc j
    rw [hx]
    exact cycleLaplacian_constant_zero c i


/-- SPECIFIED: integer-valued coordinate pairing on the finite ring. -/
def cycleInnerProduct (x y : CycleState) : Int :=
  sumFinInt 12 (fun i => x i * y i)

/-- PROVED: the ring Laplacian is self-adjoint under `cycleInnerProduct`.
Axiom dependencies: `propext`, `Quot.sound`. -/
theorem cycleLaplacian_symmetric (x y : CycleState) :
    sumFinInt 12 (fun i => x i * cycleLaplacian y i) =
      sumFinInt 12 (fun i => cycleLaplacian x i * y i) := by
  have hpred :
      sumFinInt 12 (fun i => x i * y (cyclePred i)) =
        sumFinInt 12 (fun i => x (cycleSucc i) * y i) := by
    have h := sumFinInt_finPredMod_shift 11
      (fun j => x (finSuccMod 11 j) * y j)
    simpa [cyclePred, cycleSucc, finPredMod_finSuccMod, cycleSucc_cyclePred] using h
  have hsucc :
      sumFinInt 12 (fun i => x (cyclePred i) * y i) =
        sumFinInt 12 (fun i => x i * y (cycleSucc i)) := by
    have h := sumFinInt_finSuccMod_shift 11
      (fun j => x (finPredMod 11 j) * y j)
    simpa [cyclePred, cycleSucc, finPredMod_finSuccMod, cycleSucc_cyclePred] using h.symm
  have hleft :
      sumFinInt 12 (fun i => x i * cycleLaplacian y i) =
        cycleInnerProduct x y + cycleInnerProduct x y -
          (sumFinInt 12 (fun i => x i * y (cyclePred i)) +
           sumFinInt 12 (fun i => x i * y (cycleSucc i))) := by
    calc
      _ = sumFinInt 12 (fun i =>
            (x i * y i + x i * y i) -
              (x i * y (cyclePred i) + x i * y (cycleSucc i))) := by
        apply congrArg (sumFinInt 12)
        funext i
        rw [cycleLaplacian_formula]
        simp [Int.mul_add, Int.mul_sub]
        omega
      _ = _ := by
        simp [cycleInnerProduct, sumFinInt_sub, sumFinInt_add]
  have hright :
      sumFinInt 12 (fun i => cycleLaplacian x i * y i) =
        cycleInnerProduct x y + cycleInnerProduct x y -
          (sumFinInt 12 (fun i => x (cyclePred i) * y i) +
           sumFinInt 12 (fun i => x (cycleSucc i) * y i)) := by
    calc
      _ = sumFinInt 12 (fun i =>
            (x i * y i + x i * y i) -
              (x (cyclePred i) * y i + x (cycleSucc i) * y i)) := by
        apply congrArg (sumFinInt 12)
        funext i
        rw [cycleLaplacian_formula]
        simp [Int.add_mul, Int.sub_mul]
        omega
      _ = _ := by
        simp [cycleInnerProduct, sumFinInt_sub, sumFinInt_add]
  rw [hleft, hright]
  rw [hpred, hsucc]
  omega

/-- SPECIFIED: coordinate-product pairing on a finite open path. -/
def pathInnerProduct {n : Nat} (x y : PathState n) : Int :=
  sumFinInt (n + 1) (fun v => x v * y v)

/-- PROVED: every constant state on an open path is annihilated by its Laplacian. -/
theorem pathLaplacian_constant_zero {n : Nat} (c : Int) (v : PathVertex n) :
    pathLaplacian (fun _ => c) v = 0 := by
  simp [pathLaplacian, pathDifference]

/-- PROVED: pairing a path state with the incidence Laplacian equals the edge-difference pairing. -/
theorem pathLaplacian_pairing_eq_edges {n : Nat} (x y : PathState n) :
    sumFinInt (n + 1) (fun v => x v * pathLaplacian y v) =
      sumFinInt n (fun e => pathDifference x e * pathDifference y e) := by
  have htarget :
      sumFinInt (n + 1) (fun v => x v *
        sumFinInt n (fun e => if pathTarget e = v then pathDifference y e else 0)) =
      sumFinInt n (fun e => x (pathTarget e) * pathDifference y e) := by
    calc
      _ = sumFinInt (n + 1) (fun v => sumFinInt n (fun e =>
          if pathTarget e = v then x v * pathDifference y e else 0)) := by
        apply congrArg (sumFinInt (n + 1))
        funext v
        calc
          _ = sumFinInt n (fun e => x v *
              (if pathTarget e = v then pathDifference y e else 0)) :=
                (sumFinInt_int_mul_left n (x v) _).symm
          _ = _ := by
            apply congrArg (sumFinInt n)
            funext e
            by_cases h : pathTarget e = v <;> simp [h]
      _ = sumFinInt n (fun e => sumFinInt (n + 1) (fun v =>
          if pathTarget e = v then x v * pathDifference y e else 0)) :=
            sumFinInt_swap (n + 1) n _
      _ = _ := by
        apply congrArg (sumFinInt n)
        funext e
        simpa [eq_comm] using
          (sumFinInt_singleton (n + 1) (pathTarget e)
            (fun v => x v * pathDifference y e))
  have hsource :
      sumFinInt (n + 1) (fun v => x v *
        sumFinInt n (fun e => if pathSource e = v then pathDifference y e else 0)) =
      sumFinInt n (fun e => x (pathSource e) * pathDifference y e) := by
    calc
      _ = sumFinInt (n + 1) (fun v => sumFinInt n (fun e =>
          if pathSource e = v then x v * pathDifference y e else 0)) := by
        apply congrArg (sumFinInt (n + 1))
        funext v
        calc
          _ = sumFinInt n (fun e => x v *
              (if pathSource e = v then pathDifference y e else 0)) :=
                (sumFinInt_int_mul_left n (x v) _).symm
          _ = _ := by
            apply congrArg (sumFinInt n)
            funext e
            by_cases h : pathSource e = v <;> simp [h]
      _ = sumFinInt n (fun e => sumFinInt (n + 1) (fun v =>
          if pathSource e = v then x v * pathDifference y e else 0)) :=
            sumFinInt_swap (n + 1) n _
      _ = _ := by
        apply congrArg (sumFinInt n)
        funext e
        simpa [eq_comm] using
          (sumFinInt_singleton (n + 1) (pathSource e)
            (fun v => x v * pathDifference y e))
  calc
    _ = sumFinInt (n + 1) (fun v =>
          x v * sumFinInt n (fun e =>
            if pathTarget e = v then pathDifference y e else 0) -
          x v * sumFinInt n (fun e =>
            if pathSource e = v then pathDifference y e else 0)) := by
        apply congrArg (sumFinInt (n + 1))
        funext v
        simp [pathLaplacian, Int.mul_sub]
    _ = sumFinInt (n + 1) (fun v => x v *
          sumFinInt n (fun e =>
            if pathTarget e = v then pathDifference y e else 0)) -
        sumFinInt (n + 1) (fun v => x v *
          sumFinInt n (fun e =>
            if pathSource e = v then pathDifference y e else 0)) := by
        rw [sumFinInt_sub]
    _ = _ := by rw [htarget, hsource, ← sumFinInt_sub]
    _ = _ := by
        apply congrArg (sumFinInt n)
        funext e
        simp only [pathDifference]
        rw [← Int.sub_mul]

/-- PROVED: the open-path incidence Laplacian is self-adjoint under `pathInnerProduct`. -/
theorem pathLaplacian_symmetric {n : Nat} (x y : PathState n) :
    pathInnerProduct x (fun v => pathLaplacian y v) =
      pathInnerProduct (fun v => pathLaplacian x v) y := by
  have hxy := pathLaplacian_pairing_eq_edges x y
  have hyx := pathLaplacian_pairing_eq_edges y x
  change sumFinInt (n + 1) (fun v => x v * pathLaplacian y v) =
      sumFinInt (n + 1) (fun v => pathLaplacian x v * y v)
  calc
    _ = sumFinInt n (fun e => pathDifference x e * pathDifference y e) := hxy
    _ = sumFinInt n (fun e => pathDifference y e * pathDifference x e) := by
      apply congrArg (sumFinInt n)
      funext e
      exact Int.mul_comm _ _
    _ = sumFinInt (n + 1) (fun v => y v * pathLaplacian x v) := hyx.symm
    _ = _ := by
      apply congrArg (sumFinInt (n + 1))
      funext v
      exact Int.mul_comm _ _

/-- PROVED: a zero open-path Laplacian forces every oriented edge difference to vanish. -/
theorem pathLaplacian_zero_implies_constant {n : Nat} (x : PathState n)
    (h : ∀ v : PathVertex n, pathLaplacian x v = 0) :
    ∀ i j : PathVertex n, x i = x j := by
  have henergy := pathLaplacian_pairing_eq_edges x x
  have hsquares : sumFinInt n (fun e => pathDifference x e * pathDifference x e) = 0 := by
    calc
      _ = sumFinInt (n + 1) (fun v => x v * pathLaplacian x v) := henergy.symm
      _ = sumFinInt (n + 1) (fun _ => 0) := by
        apply congrArg (sumFinInt (n + 1))
        funext v
        simp [h v]
      _ = 0 := sumFinInt_zero (n + 1)
  have hnonneg : ∀ e : PathEdge n,
      0 ≤ pathDifference x e * pathDifference x e := by
    intro e
    by_cases hz : 0 ≤ pathDifference x e
    · exact Int.mul_nonneg hz hz
    · have hneg : 0 ≤ -pathDifference x e := by omega
      have hsq := Int.mul_nonneg hneg hneg
      rw [Int.neg_mul_neg] at hsq
      exact hsq
  have hzero := sumFinInt_nonneg_eq_zero n
    (fun e => pathDifference x e * pathDifference x e) hnonneg hsquares
  have hdiff : ∀ e : PathEdge n, pathDifference x e = 0 := by
    intro e
    have hmul := hzero e
    exact (Int.mul_eq_zero.mp hmul).elim id id
  have hadj : ∀ e : PathEdge n, x (pathTarget e) = x (pathSource e) := by
    intro e
    have he := hdiff e
    dsimp [pathDifference, pathTarget, pathSource] at he
    exact Int.sub_eq_zero.mp he
  have hfrom_zero : ∀ v : PathVertex n, x v = x 0 := by
    intro v
    induction v using Fin.induction with
    | zero => rfl
    | succ e ih =>
        exact (hadj e).trans ih
  intro i j
  exact (hfrom_zero i).trans (hfrom_zero j).symm

/-- PROVED: the open-path Laplacian kernel is precisely the constant functions. -/
theorem pathLaplacian_kernel_iff_constant {n : Nat} (x : PathState n) :
    (∀ v : PathVertex n, pathLaplacian x v = 0) ↔
      ∃ c : Int, ∀ v : PathVertex n, x v = c := by
  constructor
  · intro h
    refine ⟨x 0, ?_⟩
    intro v
    exact pathLaplacian_zero_implies_constant x h v 0
  · rintro ⟨c, hc⟩ v
    have hx : x = (fun _ : PathVertex n => c) := by
      funext w
      exact hc w
    rw [hx]
    exact pathLaplacian_constant_zero c v


end Block2_1
