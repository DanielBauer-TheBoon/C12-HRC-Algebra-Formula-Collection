import Std

/-! Nullbasierte Würfeladressen. Die x-Koordinate läuft zuerst,
    danach y und z. Alle Adressen sind natürliche Zahlen. -/
namespace Adresse

abbrev Punkt := Nat × Nat × Nat
def imWuerfel (n : Nat) (p : Punkt) : Prop :=
  p.1 < n ∧ p.2.1 < n ∧ p.2.2 < n
def linear (n : Nat) (p : Punkt) : Nat :=
  p.1 + n * (p.2.1 + n * p.2.2)
def raum (n j : Nat) : Punkt :=
  (j % n, (j / n) % n, j / n / n)

theorem lineareSchranke {n : Nat} (hn : 0 < n) (p : Punkt)
    (hp : imWuerfel n p) : linear n p < n^3 := by
  rcases hp with ⟨hx,hy,hz⟩
  rw [linear, Nat.pow_succ n 2, Nat.pow_two]
  apply (Nat.div_lt_iff_lt_mul hn).mp
  rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hx, Nat.zero_add]
  apply (Nat.div_lt_iff_lt_mul hn).mp
  rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hy, Nat.zero_add]
  exact hz

theorem raumSchranke {n : Nat} (hn : 0 < n) (j : Nat)
    (hj : j < n^3) : imWuerfel n (raum n j) := by
  rw [Nat.pow_succ n 2, Nat.pow_two] at hj
  exact ⟨Nat.mod_lt j hn, Nat.mod_lt (j / n) hn,
    (Nat.div_lt_iff_lt_mul hn).mpr ((Nat.div_lt_iff_lt_mul hn).mpr hj)⟩

theorem zurueckZumPunkt {n : Nat} (hn : 0 < n) (p : Punkt)
    (hp : imWuerfel n p) : raum n (linear n p) = p := by
  rcases hp with ⟨hx,hy,_⟩
  simp only [raum, linear, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hx,
    Nat.div_eq_of_lt hy, Nat.zero_add]

/-- Die letzte Koordinate ist der verbleibende Quotient.
    Erst die Adressschranke sichert seine Lage im Würfel. -/
theorem zurueckZurZahl (n j : Nat) : linear n (raum n j) = j := by
  simp only [linear, raum, Nat.mod_add_div]

theorem sechzehn :
    linear 16 (9,8,7) = 1929 ∧ raum 16 1929 = (9,8,7) ∧
    linear 16 (15,15,15) = 4095 ∧ raum 16 4095 = (15,15,15) ∧
    ¬ imWuerfel 16 (raum 16 4096) := by
  unfold imWuerfel
  decide

end Adresse

#print axioms Adresse.lineareSchranke
#print axioms Adresse.raumSchranke
#print axioms Adresse.zurueckZumPunkt
#print axioms Adresse.zurueckZurZahl
#print axioms Adresse.sechzehn
