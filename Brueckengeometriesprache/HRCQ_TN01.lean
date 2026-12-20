/-
HRC-Q · Technische Notiz 01 · Rotationsbrücke und sichtbares Aufbausignal
Daniel Bauer · 20.12.2026 · CC BY-SA 4.0
https://creativecommons.org/licenses/by-sa/4.0/
Bezug zur Formsprache V2 · https://doi.org/10.5281/zenodo.25454309

Unsere gemeinsame Schlussfolgerung aus dem Modellvergleich

Beide Gegenläufe können innen aktiv bleiben. Für die Außenansicht zählt
auch das Signal, mit dem die Verbindung aufgebaut wird. Unterscheidet
sich dieses Signal bei zwei Innenzuständen, bleibt der Unterschied
auch bei gesperrter Nutzdatenausgabe sichtbar. Ein identischer Aufbau
lässt diese beiden Zustände am gesperrten Ausgang ununterscheidbar.

Die interne Andockspirale führt zwei Gegenläufe. Erst die gemeinsame
Auswertung bildet an einer Adresse ihre Summe. Am Platz 0 werden die
Plätze 9 und 3 gelesen. Erhöht man einen der beiden Werte von 1 auf 2,
steigt die Summe von 2 auf 3. Welcher der beiden Plätze sich geändert
hat, folgt aus dieser Summe allein nicht.

Eine passive Kopie löst für sich keine Sperre aus. Im Modell bilden
Übernahme und Abbruch einen gemeinsamen Schritt. Eine zweite Abfrage
derselben Betreiberentscheidung ändert das Ergebnis nicht. Ein eigenes
Nutzer-Veto wirkt hier auf die Nutzdatenausgabe. Wer dieses Veto
tatsächlich kontrolliert, ist eine Voraussetzung der Anwendung.

Scope · A deterministic C12 model. With payload output closed, two
observations differ exactly when their visible setup traces differ.
The model assumes a single output decision and a fixed observation
boundary. It makes no claim about physical devices or quantum states.

Prüfung mit Lean 4.11.0 · lean HRCQ_TN01.lean
-/
import Std

namespace TN01

-- Flächen A → B → C → A in den lokalen äußeren Normalenachsen.
-- Jede Drehung lässt die gemeinsame Kantenrichtung fest.
abbrev V := Int × Int × Int
def ab : V → V | (x,y,z) => (-y,x,z)
def bc : V → V | (x,y,z) => (x,-z,y)
def ca : V → V | (x,y,z) => (z,y,-x)

theorem eckrunde (y z : Int) :
    ca (bc (ab (0,y,z))) = (0,-z,y) ∧ (-z)*(-z) + y*y = y*y + z*z := by
  simp only [ab, bc, ca, Int.neg_zero, Int.neg_neg, Int.neg_mul_neg, Int.add_comm, and_self]

-- Vierteldrehungen auf zwölf Plätzen. Die Ortsfolge benötigt keine Uhr.
abbrev Ort := Fin 12
abbrev Signal := Ort → Nat
def hin (x : Signal) (i : Ort) := x (i + 9)
def gegen (x : Signal) (i : Ort) := x (i + 3)

theorem rueckweg (x : Signal) : gegen (hin x) = x ∧ hin (gegen x) = x := by
  have a : ∀ i : Ort, i + 3 + 9 = i := by decide
  have b : ∀ i : Ort, i + 9 + 3 = i := by decide
  constructor <;> funext i <;> simp only [hin, gegen, a, b]

-- Beide Rückmeldungen beziehen sich auf dieselbe lokale Vorgabe.
theorem doppelprobe (x l r : Signal) :
    (gegen l = x ∧ hin r = x) ↔ (l = hin x ∧ r = gegen x) := by
  constructor
  · rintro ⟨hl,hr⟩
    exact ⟨(rueckweg l).2.symm.trans (congrArg hin hl),
           (rueckweg r).1.symm.trans (congrArg gegen hr)⟩
  · rintro ⟨rfl,rfl⟩
    exact rueckweg x

def punkt (x : Signal) (i : Ort) := hin x i + gegen x i
def grund : Signal := fun _ => 1
def anheben (j : Ort) : Signal := fun i => if i = j then 2 else 1

theorem punktprobe :
    punkt grund 0 = 2 ∧ punkt (anheben 9) 0 = 3 ∧
    punkt (anheben 3) 0 = punkt (anheben 9) 0 ∧ anheben 3 ≠ anheben 9 := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro h
  exact (by decide : (2:Nat) ≠ 1) (congrFun h 3)

-- Eine Spur enthält ausschließlich beobachtete Werte. An einem vereinbarten
-- Prüfplatz bedeutet none kein Impuls, some 0 einen Impuls mit Wert null.
abbrev Spur := List (Option Nat)
def sichtbar (aufbau : Spur) (nutzer betrieb : Bool) (daten : List Nat) : Spur :=
  if nutzer && betrieb then aufbau ++ daten.map some else aufbau

theorem aufbauEntscheidet (a b : Spur) (x y : List Nat) (p q : Bool) :
    sichtbar a false p x = sichtbar b false q y ↔ a = b := by
  simp [sichtbar]

-- Variante mit genau einem nach außen gegebenen Aufbauwert.
theorem einPunkt (x y : Signal) (i : Ort) (u v : List Nat) (p q : Bool) :
    sichtbar [some (punkt x i)] false p u =
    sichtbar [some (punkt y i)] false q v ↔ punkt x i = punkt y i := by
  rw [aufbauEntscheidet]
  simp

theorem impuls (n : Nat) : ([none] : Spur) ≠ [some n] := by simp

theorem doppeltesVotum (b : Bool) : (b && b) = b := by cases b <;> rfl

theorem veto (a : Spur) (n : Nat) :
    sichtbar a false true [n] ≠ sichtbar a true true [n] := by
  intro h
  have k := congrArg List.length h
  simp [sichtbar] at k
  omega

-- Der Übergang bewahrt den schon freigegebenen Präfix. Eine Folge von
-- Ausgabewünschen öffnet die gesperrte Schnittstelle nicht wieder.
structure Leitung where
  offen : Bool
  ausgabe : List Nat
  kopie : Option (List Nat)

def passiv (s : Leitung) : Leitung := { s with kopie := some s.ausgabe }
def trennen (s : Leitung) : Leitung := { (passiv s) with offen := false }
def weiter (s : Leitung) (n : Nat) : Leitung :=
  if s.offen then { s with ausgabe := s.ausgabe ++ [n] } else s

theorem kopieAllein (s : Leitung) (h : s.offen = true) (n : Nat) :
    (weiter (passiv s) n).ausgabe = s.ausgabe ++ [n] := by
  simp [weiter, passiv, h]

theorem abbruch (s : Leitung) (rest : List Nat) :
    rest.foldl weiter (trennen s) = ⟨false, s.ausgabe, some s.ausgabe⟩ := by
  induction rest with
  | nil => rfl
  | cons n xs ih =>
    have halt : weiter (trennen s) n = trennen s := rfl
    rw [List.foldl_cons, halt, ih]

end TN01

#print axioms TN01.eckrunde
#print axioms TN01.rueckweg
#print axioms TN01.doppelprobe
#print axioms TN01.punktprobe
#print axioms TN01.aufbauEntscheidet
#print axioms TN01.einPunkt
#print axioms TN01.impuls
#print axioms TN01.doppeltesVotum
#print axioms TN01.veto
#print axioms TN01.kopieAllein
#print axioms TN01.abbruch
