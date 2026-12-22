import Std

/- HRC-Q · Natürliche Lesetiefen je Stamm und zwei Nebenarmen.
   Ein Viererpass K₁, W₁, K₂, W₂ addiert einmal die drei für diesen
   Pass angegebenen Tiefen. Bei Radius eins kostet jede Stufe eine
   Einheit. Nur am Übergang zum nächsten K₁ rotiert das Paket. -/
namespace Mischtiefe

abbrev Tiefe := Nat × Nat × Nat

def R (v : Tiefe) : Tiefe := (v.2.1,v.2.2,v.1)
def pass (v p : Tiefe) : Tiefe := R (v.1+p.1,v.2.1+p.2.1,v.2.2+p.2.2)
def drei (v p q r : Tiefe) : Tiefe := pass (pass (pass v p) q) r
def ende (p q r : Tiefe) : Tiefe := drei (0,0,0) p q r

def arbeit (v : Tiefe) := v.1 + v.2.1 + v.2.2
def spitze (v : Tiefe) := max v.1 (max v.2.1 v.2.2)
def budget (p q r : Tiefe) := spitze (ende p q r)
def passt (v : Tiefe) (k : Nat) := v.1 ≤ k ∧ v.2.1 ≤ k ∧ v.2.2 ≤ k

theorem verlauf (v p q r : Tiefe) :
    drei v p q r = (v.1+p.1+q.2.2+r.2.1, v.2.1+p.2.1+q.1+r.2.2,
                     v.2.2+p.2.2+q.2.1+r.1) := rfl

theorem endwerte (p q r : Tiefe) :
    ende p q r = (p.1+q.2.2+r.2.1, p.2.1+q.1+r.2.2, p.2.2+q.2.1+r.1) := by
  simp only [ende,verlauf,Nat.zero_add]

-- Bei gleichem Tiefenprofil in allen Pässen besucht jede Komponente
-- alle drei Zweige genau einmal.
theorem fest (p : Tiefe) : ende p p p = (arbeit p,arbeit p,arbeit p) := by
  simp only [endwerte,arbeit,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem gesamt (p q r : Tiefe) :
    arbeit (ende p q r) = arbeit p + arbeit q + arbeit r := by
  simp only [endwerte,arbeit,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem spitzeGenau (v : Tiefe) (k : Nat) : passt v k ↔ spitze v ≤ k := by
  unfold passt spitze
  rw [Nat.max_le,Nat.max_le]

theorem fensterGenau (p q r : Tiefe) (k : Nat) :
    passt (ende p q r) k ↔ budget p q r ≤ k :=
  spitzeGenau _ _

theorem minimum (p q r : Tiefe) :
    passt (ende p q r) (budget p q r) ∧
    ∀ k, passt (ende p q r) k → budget p q r ≤ k :=
  ⟨(fensterGenau p q r _).mpr (Nat.le_refl _),fun k => (fensterGenau p q r k).mp⟩

theorem festBudget (p : Tiefe) : budget p p p = arbeit p := by
  simp only [budget,fest,spitze,Nat.max_self]

theorem obereSchranke (p q r : Tiefe) :
    budget p q r ≤ spitze p + spitze q + spitze r := by
  obtain ⟨ps,pa,pb⟩ := (spitzeGenau p _).mpr (Nat.le_refl _)
  obtain ⟨qs,qa,qb⟩ := (spitzeGenau q _).mpr (Nat.le_refl _)
  obtain ⟨rs,ra,rb⟩ := (spitzeGenau r _).mpr (Nat.le_refl _)
  apply (fensterGenau p q r _).mp
  rw [endwerte]
  exact ⟨Nat.add_le_add (Nat.add_le_add ps qb) ra,
         Nat.add_le_add (Nat.add_le_add pa qs) rb,
         Nat.add_le_add (Nat.add_le_add pb qa) rs⟩

theorem untereSchranke (p q r : Tiefe) :
    arbeit p + arbeit q + arbeit r ≤ 3 * budget p q r := by
  obtain ⟨s,a,b⟩ := (minimum p q r).1
  rw [← gesamt,show 3 = 2+1 by rfl,Nat.add_mul,Nat.one_mul,Nat.two_mul]
  exact Nat.add_le_add (Nat.add_le_add s a) b

-- In beiden Versuchen beträgt die Summe der Einzelspitzen 12 und
-- die Gesamtarbeit 21. Nur die räumliche Verteilung ändert sich.
def P : Tiefe := (4,2,1)
def Q : Tiefe := (2,1,4)
def U : Tiefe := (1,4,2)

theorem gleicherAufwand :
    spitze P = 4 ∧ spitze Q = 4 ∧ spitze U = 4 ∧
    arbeit (ende P P P) = 21 ∧ arbeit (ende P Q U) = 21 := by decide

theorem beispiel :
    ende P P P = (7,7,7) ∧ ende P Q U = (12,6,3) ∧
    budget P P P = 7 ∧ budget P Q U = 12 := by decide

theorem fensterSieben : passt (ende P P P) 7 ∧ ¬ passt (ende P Q U) 7 := by
  rw [fensterGenau,fensterGenau]
  decide

end Mischtiefe
