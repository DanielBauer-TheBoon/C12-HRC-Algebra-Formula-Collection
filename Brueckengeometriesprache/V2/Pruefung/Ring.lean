import Std

/-! Leseschaltung und Impulsbewegung. Bezug auf die Operatorenlogik v1.1,
    S. 3, 5 und 8. Der Zahlenvergleich nutzt die ganzzahlige Teilinstanz
    mit genau zwei geordneten Vorlagen. -/
namespace Ringprobe

abbrev Ort := Fin 12
abbrev Feld := Ort → Int

def C (k : Ort) (x : Feld) (i : Ort) := x (i + k)
def U : Feld → Feld := C 4

def summe : List Ort → Ort
  | [] => 0
  | a :: rest => a + summe rest

def folge : List Ort → Feld → Feld
  | [], x => x
  | a :: rest, x => folge rest (C a x)

theorem zusammen (a b : Ort) (x : Feld) : C b (C a x) = C (a + b) x := by
  funext i
  unfold C
  apply congrArg x
  apply Fin.ext
  simp only [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]
  rw [Nat.add_assoc, Nat.add_comm b.val a.val]

theorem gruppierung (ks : List Ort) (x : Feld) : folge ks x = C (summe ks) x := by
  induction ks generalizing x with
  | nil =>
    funext i
    have h : ∀ j : Ort, j + 0 = j := by decide
    simp only [folge, summe, C, h]
  | cons a rest ih =>
    rw [folge, ih, summe, zusammen]

theorem lesespur :
    ((0:Ort)+4 = 4) ∧ ((4:Ort)+4 = 8) ∧ ((8:Ort)+4 = 0) := by decide

theorem ankerRueckweg (x : Feld) : U (U (U x)) = x := by
  have h : ∀ i : Ort, i + 4 + 4 + 4 = i := by decide
  funext i
  simp only [U, C, h]

def impuls (j : Ort) (a : Int) (i : Ort) : Int := if i = j then a else 0

theorem impulsOrt (j : Ort) (a : Int) : U (impuls j a) = impuls (j + 8) a := by
  have h : ∀ i k : Ort, i + 4 = k ↔ i = k + 8 := by decide
  funext i
  simp only [U, C, impuls, h]

theorem spur :
    U (impuls 0 1) = impuls 8 1 ∧ U (impuls 8 1) = impuls 4 1 ∧
    U (impuls 4 1) = impuls 0 1 :=
  ⟨impulsOrt 0 1, impulsOrt 8 1, impulsOrt 4 1⟩

def Q (x : Feld) : Int :=
  (List.range 12).foldl (fun s i => s + (x (Fin.ofNat i))^2) 0

def abstand2 (x y : Feld) : Int := Q (fun i => x i - y i)
def K (a b x : Feld) := if abstand2 x a ≤ abstand2 x b then a else b
def R (k : Ort) (p : Feld × Feld) : Int := Q (fun i => p.1 i + C k p.2 i)
def gabel (f g : Feld → Feld) (x : Feld) := (f x, g x)
def ausgabe (a b : Feld) : Feld → Int := (R 0) ∘ (gabel (K a b) U)

def e := impuls 0 1
def doppelt := impuls 0 2
def leer := impuls 0 0

theorem gleichstand : abstand2 e doppelt = 1 ∧ abstand2 e leer = 1 := by decide
theorem auswahl : K doppelt leer e = doppelt ∧ K leer doppelt e = leer := by
  simp only [K, gleichstand.1, gleichstand.2, Int.le_refl, if_true, and_self]
theorem endwerte : ausgabe doppelt leer e = 5 ∧ ausgabe leer doppelt e = 1 := by
  decide

#print axioms zusammen
#print axioms gruppierung
#print axioms lesespur
#print axioms ankerRueckweg
#print axioms impulsOrt
#print axioms spur
#print axioms gleichstand
#print axioms auswahl
#print axioms endwerte

end Ringprobe
