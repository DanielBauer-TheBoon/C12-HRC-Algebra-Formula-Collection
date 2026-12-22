import Lean

/-- SPECIFIED: operator-free bijectivity predicate for plain functions. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) ∧
  (∀ b, ∃ a, f a = b)

/-- PROVED: a two-sided inverse supplies injectivity and surjectivity; no axioms. -/
theorem isBijective_of_twoSidedInverse {α β : Type} {f : α → β} {g : β → α}
    (left : ∀ a, g (f a) = a) (right : ∀ b, f (g b) = b) : IsBijective f := by
  constructor
  · intro a₁ a₂ h
    calc
      a₁ = g (f a₁) := (left a₁).symm
      _ = g (f a₂) := congrArg g h
      _ = a₂ := left a₂
  · intro b
    exact ⟨g b, right b⟩

/-- PROVED: a left inverse of `f` is injective; no axioms. -/
theorem injective_of_leftInverse {α β : Type} {f : α → β} {g : β → α}
    (left : ∀ a, g (f a) = a) : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂ := by
  intro a₁ a₂ h
  calc
    a₁ = g (f a₁) := (left a₁).symm
    _ = g (f a₂) := congrArg g h
    _ = a₂ := left a₂

/-- PROVED: a right inverse of `f` is surjective; no axioms. -/
theorem surjective_of_rightInverse {α β : Type} {f : α → β} {g : β → α}
    (right : ∀ b, f (g b) = b) : ∀ b, ∃ a, f a = b := by
  intro b
  exact ⟨g b, right b⟩

/-- PROVED: the composite of two explicitly bijective functions is bijective; no axioms. -/
theorem isBijective_comp {α β γ : Type} {f : α → β} {g : β → γ}
    (hf : IsBijective f) (hg : IsBijective g) : IsBijective (fun a => g (f a)) := by
  constructor
  · intro a₁ a₂ h
    exact hf.1 a₁ a₂ (hg.1 (f a₁) (f a₂) h)
  · intro c
    obtain ⟨b, hb⟩ := hg.2 c
    obtain ⟨a, ha⟩ := hf.2 b
    exact ⟨a, by change g (f a) = c; rw [ha, hb]⟩

/-- SPECIFIED: recursive integer sum over the canonical `Fin n` enumeration. -/
def sumFinInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f (Fin.last n) + sumFinInt n (fun i => f i.castSucc)

/-- PROVED: additivity of `sumFinInt`; axiom dependency `propext`. -/
theorem sumFinInt_add (n : Nat) (f g : Fin n → Int) :
    sumFinInt n (fun i => f i + g i) = sumFinInt n f + sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFinInt, ih, Int.add_assoc, Int.add_left_comm, Int.add_comm]

/-- PROVED: negation is preserved by `sumFinInt`; axiom dependency `propext`. -/
theorem sumFinInt_neg (n : Nat) (f : Fin n → Int) :
    sumFinInt n (fun i => -f i) = -sumFinInt n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFinInt, ih, Int.neg_add]

/-- PROVED: subtraction is preserved by `sumFinInt`; axiom dependency `propext`. -/
theorem sumFinInt_sub (n : Nat) (f g : Fin n → Int) :
    sumFinInt n (fun i => f i - g i) = sumFinInt n f - sumFinInt n g := by
  simp [Int.sub_eq_add_neg, sumFinInt_add, sumFinInt_neg]

/-- PROVED: scalar multiplication by an integer is preserved; axiom dependency `propext`. -/
theorem sumFinInt_int_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    sumFinInt n (fun i => c * f i) = c * sumFinInt n f := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih => simp [sumFinInt, ih, Int.mul_add]

/-- PROVED: the sum of a constant integer function is cardinality times its value.
Axiom dependency: `propext`. -/
theorem sumFinInt_const (n : Nat) (c : Int) :
    sumFinInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih =>
      change c + sumFinInt n (fun _ => c) = ((n : Int) + 1) * c
      rw [ih]
      calc
        c + (n : Int) * c = 1 * c + (n : Int) * c := by simp
        _ = (1 + (n : Int)) * c := by rw [← Int.add_mul]
        _ = ((n : Int) + 1) * c := by congr 1 <;> omega

/-- PROVED: the recursive finite sum of the zero function is zero. -/
theorem sumFinInt_zero (n : Nat) : sumFinInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFinInt, ih]

/-- PROVED: a Finite sum with one equality-supported term reduces to that term. -/
theorem sumFinInt_singleton (n : Nat) (a : Fin n) (f : Fin n → Int) :
    sumFinInt n (fun i => if i = a then f i else 0) = f a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
      refine Fin.lastCases (motive := fun a =>
        sumFinInt (n + 1) (fun i => if i = a then f i else 0) = f a) ?_ ?_ a
      · have hlast : ∀ i : Fin n, i.castSucc ≠ Fin.last n := by
          intro i h
          have hv := congrArg Fin.val h
          simp at hv
          omega
        simp [sumFinInt, hlast, sumFinInt_zero]
      · intro i
        have hlast : Fin.last n ≠ i.castSucc := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          omega
        simp [sumFinInt, hlast, Fin.castSucc_inj, ih]

/-- PROVED: the order of two recursive finite integer sums can be exchanged. -/
theorem sumFinInt_swap (m n : Nat) (f : Fin m → Fin n → Int) :
    sumFinInt m (fun i => sumFinInt n (fun j => f i j)) =
      sumFinInt n (fun j => sumFinInt m (fun i => f i j)) := by
  induction m with
  | zero =>
      have hzero : ∀ n : Nat, sumFinInt n (fun _ => 0) = 0 := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => simp [sumFinInt, ih]
      simp [sumFinInt, hzero]
  | succ m ih =>
      simp only [sumFinInt]
      rw [sumFinInt_add, ih]

/-- PROVED: a finite sum of pointwise nonnegative integers is nonnegative. -/
theorem sumFinInt_nonneg (n : Nat) (f : Fin n → Int)
    (h : ∀ i, 0 ≤ f i) : 0 ≤ sumFinInt n f := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih =>
      simp only [sumFinInt]
      have hlast := h (Fin.last n)
      have hrest := ih (fun i => f i.castSucc) (by intro i; exact h i.castSucc)
      omega

/-- PROVED: a zero finite sum of nonnegative terms has every term zero. -/
theorem sumFinInt_nonneg_eq_zero (n : Nat) (f : Fin n → Int)
    (h : ∀ i, 0 ≤ f i) (hs : sumFinInt n f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
      have hlast_nonneg := h (Fin.last n)
      have hrest_nonneg := sumFinInt_nonneg n (fun i => f i.castSucc)
        (by intro i; exact h i.castSucc)
      have hlast_zero : f (Fin.last n) = 0 := by
        simp only [sumFinInt] at hs
        omega
      have hrest_zero : sumFinInt n (fun i => f i.castSucc) = 0 := by
        simp only [sumFinInt] at hs
        omega
      intro i
      refine Fin.lastCases hlast_zero (fun j => ?_) i
      exact ih (fun j => f j.castSucc) (by intro j; exact h j.castSucc) hrest_zero j

/-- SPECIFIED: a rectangular finite sum over two `Fin` coordinates. -/
def sumFin2Int (m n : Nat) (f : Fin m → Fin n → Int) : Int :=
  sumFinInt n (fun j => sumFinInt m (fun i => f i j))

/-- PROVED: the order of two rectangular finite integer sums can be exchanged. -/
theorem sumFin2Int_interchange (m n p q : Nat)
    (f : Fin m → Fin n → Fin p → Fin q → Int) :
    sumFin2Int m n (fun i j => sumFin2Int p q (fun k l => f i j k l)) =
      sumFin2Int p q (fun k l => sumFin2Int m n (fun i j => f i j k l)) := by
  unfold sumFin2Int
  calc
    _ = sumFinInt n (fun j => sumFinInt q (fun l =>
          sumFinInt m (fun i => sumFinInt p (fun k => f i j k l)))) := by
      apply congrArg (sumFinInt n)
      funext j
      exact sumFinInt_swap m q (fun i l => sumFinInt p (fun k => f i j k l))
    _ = sumFinInt n (fun j => sumFinInt q (fun l =>
          sumFinInt p (fun k => sumFinInt m (fun i => f i j k l)))) := by
      apply congrArg (sumFinInt n)
      funext j
      apply congrArg (sumFinInt q)
      funext l
      exact sumFinInt_swap m p (fun i k => f i j k l)
    _ = sumFinInt q (fun l => sumFinInt n (fun j =>
          sumFinInt p (fun k => sumFinInt m (fun i => f i j k l)))) := by
      exact sumFinInt_swap n q
        (fun j l => sumFinInt p (fun k => sumFinInt m (fun i => f i j k l)))
    _ = sumFinInt q (fun l => sumFinInt p (fun k =>
          sumFinInt n (fun j => sumFinInt m (fun i => f i j k l)))) := by
      apply congrArg (sumFinInt q)
      funext l
      exact sumFinInt_swap n p (fun j k => sumFinInt m (fun i => f i j k l))

/-- PROVED: rectangular sums preserve multiplication by a fixed integer. -/
theorem sumFin2Int_mul_const (m n : Nat) (c : Int) (f : Fin m → Fin n → Int) :
    sumFin2Int m n (fun i j => f i j * c) = sumFin2Int m n f * c := by
  unfold sumFin2Int
  calc
    _ = sumFinInt n (fun j => sumFinInt m (fun i => c * f i j)) := by
      apply congrArg (sumFinInt n)
      funext j
      apply congrArg (sumFinInt m)
      funext i
      exact Int.mul_comm _ _
    _ = sumFinInt n (fun j => c * sumFinInt m (fun i => f i j)) := by
      apply congrArg (sumFinInt n)
      funext j
      exact sumFinInt_int_mul_left m c (fun i => f i j)
    _ = c * sumFinInt n (fun j => sumFinInt m (fun i => f i j)) :=
      sumFinInt_int_mul_left n c (fun j => sumFinInt m (fun i => f i j))
    _ = _ := by rw [Int.mul_comm]

/-- SPECIFIED: successor modulo the positive cardinality `n + 1`. -/
def finSuccMod (n : Nat) (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨(i.val + 1) % (n + 1), Nat.mod_lt _ (by omega)⟩

/-- SPECIFIED: predecessor modulo the positive cardinality `n + 1`. -/
def finPredMod (n : Nat) (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨(i.val + n) % (n + 1), Nat.mod_lt _ (by omega)⟩

/-- PROVED: successor after modular predecessor is the identity; dependencies `propext`, `Quot.sound`. -/
theorem finSuccMod_finPredMod (n : Nat) (i : Fin (n + 1)) :
    finSuccMod n (finPredMod n i) = i := by
  apply Fin.ext
  dsimp [finSuccMod, finPredMod]
  by_cases h0 : i.val = 0
  · simp [h0]
  · have hpos : 1 ≤ i.val := by omega
    have hmod : (i.val + n) % (n + 1) = i.val - 1 := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      have hs : i.val + n - (n + 1) = i.val - 1 := by omega
      rw [hs, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    rw [Nat.mod_eq_of_lt (by omega : i.val - 1 + 1 < n + 1)]
    exact Nat.sub_add_cancel hpos

/-- PROVED: predecessor after modular successor is the identity; dependencies `propext`, `Quot.sound`. -/
theorem finPredMod_finSuccMod (n : Nat) (i : Fin (n + 1)) :
    finPredMod n (finSuccMod n i) = i := by
  apply Fin.ext
  dsimp [finSuccMod, finPredMod]
  by_cases hlast : i.val = n
  · have hm : n % (n + 1) = n := Nat.mod_eq_of_lt (by omega)
    simpa [hlast] using hm
  · have hlt : i.val < n := by omega
    have hs : (i.val + 1) % (n + 1) = i.val + 1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hs]
    have hp : (i.val + 1 + n) % (n + 1) = i.val := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      have hsub : i.val + 1 + n - (n + 1) = i.val := by omega
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
    exact hp

/-- PROVED: modular successor sends the last index to zero; dependencies `propext`, `Quot.sound`. -/
theorem finSuccMod_last (n : Nat) :
    finSuccMod n (Fin.last n) = 0 := by
  apply Fin.ext
  simp [finSuccMod]

/-- PROVED: modular successor on a cast successor agrees with `Fin.succ`; dependencies `propext`, `Quot.sound`. -/
theorem finSuccMod_castSucc {n : Nat} (i : Fin n) :
    finSuccMod n i.castSucc = i.succ := by
  apply Fin.ext
  change (↑i.castSucc + 1) % (n + 1) = ↑i + 1
  have hval : (↑i.castSucc : Nat) = ↑i := rfl
  rw [hval, Nat.mod_eq_of_lt (by omega)]

/-- PROVED: adjacent successor differences telescope to the endpoint difference.
Axiom dependencies: `propext`, `Quot.sound`. -/
theorem sumFinInt_successor_sub_castSucc (n : Nat) (f : Fin (n + 1) → Int) :
    sumFinInt n (fun i => f i.succ - f i.castSucc) =
      f (Fin.last n) - f 0 := by
  induction n with
  | zero =>
      have hz : Fin.last 0 = (0 : Fin 1) := by
        apply Fin.ext
        rfl
      simp [sumFinInt, hz]
  | succ n ih =>
      have hsum :
          sumFinInt n (fun e => f e.castSucc.succ - f e.castSucc.castSucc) =
            f (Fin.last n).castSucc - f 0 := by
        simpa using (ih (fun v => f v.castSucc))
      simp only [sumFinInt]
      rw [hsum]
      have hlast : (Fin.last n).succ = Fin.last (n + 1) := by
        apply Fin.ext
        rfl
      rw [hlast]
      omega

/-- PROVED: summing an integer-valued function is invariant under modular successor.
Axiom dependencies: `propext`, `Quot.sound`. -/
theorem sumFinInt_finSuccMod_shift (n : Nat) (f : Fin (n + 1) → Int) :
    sumFinInt (n + 1) (fun i => f (finSuccMod n i)) =
      sumFinInt (n + 1) f := by
  have hdiff := sumFinInt_sub n (fun i => f i.succ) (fun i => f i.castSucc)
  have htel := sumFinInt_successor_sub_castSucc n f
  rw [hdiff] at htel
  simp only [sumFinInt, finSuccMod_last, finSuccMod_castSucc]
  omega

/-- PROVED: summing is invariant under modular predecessor as well.
Axiom dependencies: `propext`, `Quot.sound`. -/
theorem sumFinInt_finPredMod_shift (n : Nat) (f : Fin (n + 1) → Int) :
    sumFinInt (n + 1) (fun i => f (finPredMod n i)) =
      sumFinInt (n + 1) f := by
  have h := sumFinInt_finSuccMod_shift n (fun i => f (finPredMod n i))
  simpa [finPredMod_finSuccMod] using h.symm
