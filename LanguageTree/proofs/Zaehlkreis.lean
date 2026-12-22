import Bruecke

/- Der volle Schrittzähler n beginnt bei 0. Die Stationsnummern
   0,1,2,3 bezeichnen K1,W1,K2,W2. Im Übergang W2 → K1
   schaltet die gewählte Regel genau einmal um. -/
namespace Zaehlkreis

def platz (n : Nat) := n % 12
def station (n : Nat) := n % 4
def impuls (n : Nat) := if station n = 3 then 1 else 0
def schaltungen (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => schaltungen n k + impuls (n+k)

theorem rahmen (n : Nat) :
    Bruecke.zaehler (Bruecke.teile n).1 (Bruecke.teile n).2 = n ∧
    (Bruecke.teile n).2 = platz n ∧ station n = platz n % 4 := by
  unfold Bruecke.zaehler Bruecke.teile platz station
  exact ⟨by omega, rfl, by omega⟩

theorem uebergang (n : Nat) :
    (impuls n = 1 ↔ station n = 3 ∧ station (n+1) = 0) ∧
    (n+1)/4 = n/4 + impuls n := by
  unfold impuls station
  cases Nat.decEq (n%4) 3 with
  | isTrue h =>
    rw [if_pos h]
    exact ⟨⟨fun _ => ⟨h,by omega⟩, fun _ => rfl⟩,by omega⟩
  | isFalse h =>
    rw [if_neg h]
    exact ⟨⟨fun he => False.elim (Nat.zero_ne_one he), fun he => False.elim (h he.1)⟩,by omega⟩

-- Die Rekursion zählt jeden Einzelschritt, auch bei Start mitten im Block.
theorem schaltzahl (n k : Nat) :
    schaltungen n k = (n+k)/4 - n/4 := by
  induction k with
  | zero => simp only [schaltungen, Nat.add_zero, Nat.sub_self]
  | succ k ih =>
    rw [schaltungen, ih]
    have h := (uebergang (n+k)).2
    omega

theorem abNull (k : Nat) : schaltungen 0 k = k/4 := by
  rw [schaltzahl]
  omega

theorem verkettung (n k j : Nat) :
    schaltungen n (k+j) = schaltungen n k + schaltungen (n+k) j := by
  rw [schaltzahl, schaltzahl, schaltzahl]
  omega

theorem vierSchritte (n : Nat) :
    station (n+4) = station n ∧ schaltungen n 4 = 1 ∧ platz (n+4) ≠ platz n := by
  rw [schaltzahl]
  unfold platz station
  exact ⟨by omega,by omega,by omega⟩

theorem volleRunde (n : Nat) :
    platz (n+12) = platz n ∧ station (n+12) = station n ∧
    schaltungen n 12 = 3 ∧ (n+12)/12 = n/12 + 1 ∧ n+12 ≠ n := by
  rw [schaltzahl]
  unfold platz station
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem keinFruehschluss (n k : Nat) (h : 0 < k) (h' : k < 12) :
    platz (n+k) ≠ platz n := by
  unfold platz
  omega

theorem gleichphase (n k : Nat) :
    (platz (n+k) = platz n ∧ station (n+k) = station n) ↔ 12 ∣ k := by
  rw [Nat.dvd_iff_mod_eq_zero]
  unfold platz station
  constructor
  · intro h
    omega
  · intro h
    exact ⟨by omega,by omega⟩

-- Bei bekanntem k gibt es genau dann einen zulässigen Anfangszähler,
-- wenn die Rückrechnung nicht unter null führt.
theorem rueckweg (ende k : Nat) :
    (∃ start, start + k = ende) ↔ k ≤ ende := by
  constructor
  · intro ⟨start,h⟩
    omega
  · intro h
    exact ⟨ende-k,by omega⟩

theorem eindeutig (ende k : Nat) (h : k ≤ ende) :
    (ende-k)+k = ende ∧ ∀ n : Nat, n+k = ende → n = ende-k := by
  constructor
  · omega
  · intro n hn
    omega

theorem ohneSchrittzahl :
    0+12 = (8:Nat)+4 ∧ 0 ≠ (8:Nat) ∧ schaltungen 0 12 ≠ schaltungen 8 4 := by
  decide

theorem gleicherOrt :
    platz 0 = platz 12 ∧ station 0 = station 12 ∧
    Bruecke.teile 0 ≠ Bruecke.teile 12 := by decide

end Zaehlkreis
