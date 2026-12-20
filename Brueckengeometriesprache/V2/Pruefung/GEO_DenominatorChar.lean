import GEO_BaseBridge

namespace GeometryGrammarV01

/-- A positive denominator is 10-supported when it divides a product of a
    power of 2 and a power of 5. This is the exact finite-prime-support form
    needed for terminating decimal expansions, stated without a factorization
    API. -/
def tenSupported (q : Nat) : Prop :=
  0 < q ∧ ∃ a b : Nat, q ∣ 2 ^ a * 5 ^ b

/-- A positive denominator is 12-supported when it divides a product of a
    power of 2 and a power of 3. -/
def twelveSupported (q : Nat) : Prop :=
  0 < q ∧ ∃ a b : Nat, q ∣ 2 ^ a * 3 ^ b

/-- A positive denominator is dyadic when it divides a power of 2. -/
def dyadicSupported (q : Nat) : Prop :=
  0 < q ∧ ∃ a : Nat, q ∣ 2 ^ a

/-- Coprimality is preserved when the left argument is raised to a natural
    power. The proof uses only the elementary gcd product bound. -/
theorem gcd_pow_right_one (a b n : Nat) (h : Nat.gcd a b = 1) :
    Nat.gcd (a ^ n) b = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ]
    have hm : Nat.gcd b (a ^ n * a) ∣ Nat.gcd b (a ^ n) * Nat.gcd b a :=
      Nat.gcd_mul_dvd_mul_gcd b (a ^ n) a
    rw [Nat.gcd_comm b (a ^ n), ih, Nat.gcd_comm b a, h] at hm
    have hone : Nat.gcd b (a ^ n * a) ∣ 1 := by simpa using hm
    calc
      Nat.gcd (a ^ n * a) b = Nat.gcd b (a ^ n * a) := Nat.gcd_comm _ _
      _ = 1 := Nat.dvd_one.mp hone

/-- Coprime bases remain coprime after independent natural powers. -/
theorem gcd_pow_pow_one (a b m n : Nat) (h : Nat.gcd a b = 1) :
    Nat.gcd (a ^ m) (b ^ n) = 1 := by
  have hm : Nat.gcd (a ^ m) b = 1 := gcd_pow_right_one a b m h
  have hsymm : Nat.gcd b (a ^ m) = 1 := by
    rw [Nat.gcd_comm]
    exact hm
  have hn : Nat.gcd (b ^ n) (a ^ m) = 1 :=
    gcd_pow_right_one b (a ^ m) n hsymm
  calc
    Nat.gcd (a ^ m) (b ^ n) = Nat.gcd (b ^ n) (a ^ m) := Nat.gcd_comm _ _
    _ = 1 := hn

/-- The powers of five and three are coprime, proved from the computed base
    gcd and the power lemma above. -/
theorem gcd_five_pow_three_pow_one (b d : Nat) :
    Nat.gcd (5 ^ b) (3 ^ d) = 1 := by
  exact gcd_pow_pow_one 5 3 b d (by decide)

/-- Every denominator supported on 2 and 5 divides a finite decimal grid. -/
theorem tenSupported_terminates (q : Nat) (h : tenSupported q) :
    terminatesInBase q 10 := by
  rcases h with ⟨hq, a, b, hab⟩
  refine ⟨hq, ?_⟩
  let n := max a b
  refine ⟨n, ?_⟩
  have ha : a ≤ n := Nat.le_max_left a b
  have hb : b ≤ n := Nat.le_max_right a b
  have h2 : 2 ^ a ∣ 2 ^ n := Nat.pow_dvd_pow _ ha
  have h5 : 5 ^ b ∣ 5 ^ n := Nat.pow_dvd_pow _ hb
  have hm : 2 ^ a * 5 ^ b ∣ 2 ^ n * 5 ^ n := Nat.mul_dvd_mul h2 h5
  have hgrid : 2 ^ n * 5 ^ n = baseGrid 10 n := by
    change 2 ^ n * 5 ^ n = 10 ^ n
    rw [← Nat.mul_pow]
  rw [← hgrid]
  exact Nat.dvd_trans hab hm

/-- Every denominator supported on 2 and 3 divides a finite base-12 grid. -/
theorem twelveSupported_terminates (q : Nat) (h : twelveSupported q) :
    terminatesInBase q 12 := by
  rcases h with ⟨hq, a, b, hab⟩
  refine ⟨hq, ?_⟩
  let n := a + b
  refine ⟨n, ?_⟩
  have hn2 : a ≤ 2 * n := by
    dsimp [n]
    have h₁ : a ≤ a + b := Nat.le_add_right a b
    have h₂ : a + b ≤ (a + b) * 2 :=
      Nat.le_mul_of_pos_right (a + b) (by decide : 0 < 2)
    calc
      a ≤ a + b := h₁
      _ ≤ 2 * (a + b) := by simpa [Nat.mul_comm] using h₂
  have hn3 : b ≤ n := by
    dsimp [n]
    exact Nat.le_add_left b a
  have h2 : 2 ^ a ∣ 2 ^ (2 * n) := Nat.pow_dvd_pow _ hn2
  have h3 : 3 ^ b ∣ 3 ^ n := Nat.pow_dvd_pow _ hn3
  have hm : 2 ^ a * 3 ^ b ∣ 2 ^ (2 * n) * 3 ^ n := Nat.mul_dvd_mul h2 h3
  have hgrid : 2 ^ (2 * n) * 3 ^ n = baseGrid 12 n := by
    change 2 ^ (2 * n) * 3 ^ n = (2 ^ 2 * 3) ^ n
    rw [Nat.pow_mul, Nat.mul_pow]
  rw [← hgrid]
  exact Nat.dvd_trans hab hm

/-- The converses from finite grids to the exact support predicates. -/
theorem terminates_10_tenSupported (q : Nat) (h : terminatesInBase q 10) :
    tenSupported q := by
  rcases h with ⟨hq, n, hn⟩
  refine ⟨hq, n, n, ?_⟩
  have hgrid : baseGrid 10 n = 2 ^ n * 5 ^ n := by
    change 10 ^ n = 2 ^ n * 5 ^ n
    rw [← Nat.mul_pow]
  rw [hgrid] at hn
  exact hn

theorem terminates_12_twelveSupported (q : Nat) (h : terminatesInBase q 12) :
    twelveSupported q := by
  rcases h with ⟨hq, n, hn⟩
  refine ⟨hq, 2 * n, n, ?_⟩
  have hgrid : baseGrid 12 n = 2 ^ (2 * n) * 3 ^ n := by
    change (2 ^ 2 * 3) ^ n = 2 ^ (2 * n) * 3 ^ n
    rw [Nat.mul_pow, ← Nat.pow_mul]
  rw [hgrid] at hn
  exact hn

theorem terminates_10_iff_tenSupported (q : Nat) :
    terminatesInBase q 10 ↔ tenSupported q := by
  constructor
  · exact terminates_10_tenSupported q
  · exact tenSupported_terminates q

theorem terminates_12_iff_twelveSupported (q : Nat) :
    terminatesInBase q 12 ↔ twelveSupported q := by
  constructor
  · exact terminates_12_twelveSupported q
  · exact twelveSupported_terminates q

/-- A dyadic denominator terminates in both bases. -/
theorem dyadic_terminates_both (q : Nat) (h : dyadicSupported q) :
    terminatesInBase q 10 ∧ terminatesInBase q 12 := by
  rcases h with ⟨hq, a, ha⟩
  constructor
  · refine ⟨hq, a, ?_⟩
    have hpow : q ∣ 2 ^ a * 5 ^ a := Nat.dvd_trans ha (Nat.dvd_mul_right (2 ^ a) (5 ^ a))
    have hgrid : 2 ^ a * 5 ^ a = baseGrid 10 a := by
      change 2 ^ a * 5 ^ a = 10 ^ a
      rw [← Nat.mul_pow]
    rw [← hgrid]
    exact hpow
  · let n := a
    refine ⟨hq, n, ?_⟩
    have hpow : 2 ^ a ∣ 2 ^ (2 * n) * 3 ^ n := by
      have hle : a ≤ 2 * n := by
        dsimp [n]
        have h := Nat.le_mul_of_pos_right a (by decide : 0 < 2)
        simpa [Nat.mul_comm] using h
      exact Nat.dvd_trans (Nat.pow_dvd_pow _ hle) (Nat.dvd_mul_right (2 ^ (2 * n)) (3 ^ n))
    have hgrid : 2 ^ (2 * n) * 3 ^ n = baseGrid 12 n := by
      change 2 ^ (2 * n) * 3 ^ n = (2 ^ 2 * 3) ^ n
      rw [Nat.pow_mul, Nat.mul_pow]
    rw [← hgrid]
    exact Nat.dvd_trans ha hpow

/-- If a positive denominator divides one decimal grid and one duodecimal
    grid, it divides a power of two. We equalize the two powers of two by
    multiplying the divisibility witness with the smaller exponent, then use
    the exact gcd of the remaining powers of five and three. -/
theorem joint_terminates_dyadic (q : Nat)
    (h10 : terminatesInBase q 10) (h12 : terminatesInBase q 12) :
    dyadicSupported q := by
  rcases terminates_10_tenSupported q h10 with ⟨hq, a, b, hab⟩
  rcases terminates_12_twelveSupported q h12 with ⟨_, c, d, hcd⟩
  by_cases hac : a ≤ c
  · let extra := c - a
    have hpow : 2 ^ a * 2 ^ extra = 2 ^ c := by
      dsimp [extra]
      rw [← Nat.pow_add, Nat.add_comm, Nat.sub_add_cancel hac]
    have hlift : q ∣ (2 ^ a * 5 ^ b) * 2 ^ extra :=
      Nat.dvd_trans hab (Nat.dvd_mul_right (2 ^ a * 5 ^ b) (2 ^ extra))
    have hfactor : (2 ^ a * 5 ^ b) * 2 ^ extra = 2 ^ c * 5 ^ b := by
      calc
        (2 ^ a * 5 ^ b) * 2 ^ extra = (2 ^ a * 2 ^ extra) * 5 ^ b := by
          rw [Nat.mul_assoc, Nat.mul_comm (5 ^ b) (2 ^ extra), ← Nat.mul_assoc]
        _ = 2 ^ c * 5 ^ b := by rw [hpow]
    have hgcd : Nat.gcd (2 ^ c * 5 ^ b) (2 ^ c * 3 ^ d) = 2 ^ c := by
      rw [Nat.gcd_mul_left, gcd_five_pow_three_pow_one]
      simp
    have hdiv : q ∣ Nat.gcd (2 ^ c * 5 ^ b) (2 ^ c * 3 ^ d) :=
      Nat.dvd_gcd (by rw [← hfactor]; exact hlift) hcd
    refine ⟨hq, c, ?_⟩
    rw [hgcd] at hdiv
    exact hdiv
  · have hca : c ≤ a := Nat.le_of_not_ge hac
    let extra := a - c
    have hpow : 2 ^ c * 2 ^ extra = 2 ^ a := by
      dsimp [extra]
      rw [← Nat.pow_add, Nat.add_comm, Nat.sub_add_cancel hca]
    have hlift : q ∣ (2 ^ c * 3 ^ d) * 2 ^ extra :=
      Nat.dvd_trans hcd (Nat.dvd_mul_right (2 ^ c * 3 ^ d) (2 ^ extra))
    have hfactor : (2 ^ c * 3 ^ d) * 2 ^ extra = 2 ^ a * 3 ^ d := by
      calc
        (2 ^ c * 3 ^ d) * 2 ^ extra = (2 ^ c * 2 ^ extra) * 3 ^ d := by
          rw [Nat.mul_assoc, Nat.mul_comm (3 ^ d) (2 ^ extra), ← Nat.mul_assoc]
        _ = 2 ^ a * 3 ^ d := by rw [hpow]
    have hgcd : Nat.gcd (2 ^ a * 5 ^ b) (2 ^ a * 3 ^ d) = 2 ^ a := by
      rw [Nat.gcd_mul_left, gcd_five_pow_three_pow_one]
      simp
    have hdiv : q ∣ Nat.gcd (2 ^ a * 5 ^ b) (2 ^ a * 3 ^ d) :=
      Nat.dvd_gcd hab (by rw [← hfactor]; exact hlift)
    refine ⟨hq, a, ?_⟩
    rw [hgcd] at hdiv
    exact hdiv

/-- A positive denominator terminates in both bases exactly when it is
    supported by a power of two. -/
theorem terminates_10_and_12_iff_dyadic (q : Nat) :
    (terminatesInBase q 10 ∧ terminatesInBase q 12) ↔ dyadicSupported q := by
  constructor
  · exact fun h => joint_terminates_dyadic q h.1 h.2
  · exact dyadic_terminates_both q

end GeometryGrammarV01
