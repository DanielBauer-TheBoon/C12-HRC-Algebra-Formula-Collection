import Sprachtabelle
import Projektion
import Vergleich
import Lokal

namespace Formsprache
open Grundalgebra

/-- Vom typisierten Wort über den gelesenen Term zur Befehlsfolge und zum Bitstrom. -/
def uebertragen (ρ : Belegung) (w : List Zeichen) : Option Q :=
  (term w).bind fun t => Binaer.auswerten ρ (Binaer.encode (kompiliere t))

theorem durchlauf (ρ : Belegung) (t : Term) :
    uebertragen ρ (schreibe t) = direkt ρ t := by
  unfold uebertragen
  rw [ruecklesen]
  exact Binaer.auswertung_korrekt ρ t

/-- Dieselbe Sperre gilt über den gesamten Programmweg. -/
theorem durchlaufNull (ρ : Belegung) (t : Term) :
    uebertragen ρ (schreibe (.bin .geteilt t (.konst (ganz 0)))) = none := by
  rw [durchlauf]
  unfold direkt
  cases direkt ρ t <;> rfl

theorem k04Beispiel :
    let t := Sprachtabelle.pK04_a
    Sprachtabelle.trifft (uebertragen t.env (schreibe t.ausdruck)) t.ziel = true := by
  simp only [durchlauf]
  exact Sprachtabelle.pK04_a_wert

end Formsprache
#print axioms Formsprache.durchlauf
#print axioms Formsprache.durchlaufNull
#print axioms Formsprache.k04Beispiel
