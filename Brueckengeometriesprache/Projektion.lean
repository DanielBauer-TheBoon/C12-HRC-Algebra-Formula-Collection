import Std

/- Alle Ortszähler beziehen sich auf dieselbe Mitte und denselben Rahmen.
   Bei gemeinsamem Koordinatennenner s ist der Nenner der Quadrate s·s.
   Die 26 Sternrichtungen behalten ihre ganzzahligen Komponenten. -/
namespace Projektion

abbrev Punkt := Int × Int × Int
def relativ (p o : Punkt) : Punkt := (p.1-o.1, p.2.1-o.2.1, p.2.2-o.2.2)
def versatz (p h : Punkt) : Punkt := (p.1+h.1, p.2.1+h.2.1, p.2.2+h.2.2)

theorem festerBezug (p o h : Punkt) :
    relativ (versatz p h) (versatz o h) = relativ p o := by
  simp only [relativ, versatz, Prod.mk.injEq]
  exact ⟨by omega, by omega, by omega⟩

def q (x : Int) := x*x
def ebene (x y : Int) := q x + q y
def raum (x y z : Int) := q x + q y + q z

-- Eine Ebene und die fehlende Achse ergeben denselben Raumwert.
theorem ergaenzung (x y z : Int) :
    ebene x y + q z = raum x y z ∧ ebene y z + q x = raum x y z ∧
    ebene x z + q y = raum x y z ∧
    ebene x y + ebene y z + ebene x z = 2 * raum x y z := by
  unfold ebene raum
  exact ⟨by omega, by omega, by omega, by omega⟩

-- Alle drei Ebenen bestimmen die Teilquadrate, nicht die Vorzeichen.
theorem rueckweg (x y z : Int) :
    ebene x y + ebene x z - ebene y z = 2*q x ∧
    ebene x y + ebene y z - ebene x z = 2*q y ∧
    ebene x z + ebene y z - ebene x y = 2*q z := by
  unfold ebene
  exact ⟨by omega, by omega, by omega⟩

-- Jedes Gegenpaar trägt zwei gerichtete Skalarprodukte bei.
def paar (u : Int) := q u + q (-u)
def vier (u v : Int) := paar (u+v) + paar (u-v)
def sechs (x y z : Int) := paar x + paar y + paar z
def zwoelf (x y z : Int) := vier x y + vier y z + vier x z
def acht (x y z : Int) := vier (x+y) z + vier (x-y) z

theorem gegenpaar (u : Int) : paar u = 2*q u := by
  unfold paar q
  rw [Int.neg_mul_neg]
  omega

theorem diagonalen (u v : Int) : q (u+v) + q (u-v) = 2*ebene u v := by
  simp only [ebene, q, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
  omega

theorem ebeneVier (u v : Int) : vier u v = 4*ebene u v := by
  rw [vier, gegenpaar, gegenpaar]
  have h := diagonalen u v
  omega

theorem stern (x y z : Int) :
    sechs x y z = 2*raum x y z ∧ zwoelf x y z = 8*raum x y z ∧
    acht x y z = 8*raum x y z := by
  have h := diagonalen x y
  simp only [sechs, zwoelf, acht, gegenpaar, ebeneVier, ebene, raum] at *
  exact ⟨by omega, by omega, by omega⟩

abbrev gleich (a b c d : Int) : Prop := 0 < b ∧ 0 < d ∧ a*d = c*b

-- Rückführung aller Auslesesummen auf R², auch bei R² = 0.
-- Hier wird die jeweilige Summe geteilt, keine Richtung auf Länge eins gesetzt.
theorem messwert (x y z s : Int) (hs : 0 < s) :
    gleich (q x + q y + q z) (q s) (raum x y z) (q s) ∧
    gleich (ebene x y + ebene y z + ebene x z) (2*q s) (raum x y z) (q s) ∧
    gleich (sechs x y z) (2*q s) (raum x y z) (q s) ∧
    gleich (zwoelf x y z) (8*q s) (raum x y z) (q s) ∧
    gleich (acht x y z) (8*q s) (raum x y z) (q s) := by
  have hp : 0 < q s := Int.mul_pos hs hs
  have teil (k a : Int) (hk : 0 < k) (ha : a = k*raum x y z) :
      gleich a (k*q s) (raum x y z) (q s) := by
    refine ⟨Int.mul_pos hk hp, hp, ?_⟩
    rw [ha]
    ac_rfl
  obtain ⟨h6, h12, h8⟩ := stern x y z
  exact ⟨⟨hp,hp,rfl⟩, teil 2 _ (by decide) (ergaenzung x y z).2.2.2,
    teil 2 _ (by decide) h6, teil 8 _ (by decide) h12, teil 8 _ (by decide) h8⟩

-- Erweitern aller Koordinatenbrüche um denselben positiven Faktor.
theorem umrechnung (x y z s k : Int) (hs : 0 < s) (hk : 0 < k) :
    gleich (raum (k*x) (k*y) (k*z)) (q (k*s)) (raum x y z) (q s) := by
  have sk (a : Int) : q (k*a) = q k * q a := by unfold q; ac_rfl
  have hp := Int.mul_pos hk hs
  refine ⟨Int.mul_pos hp hp, Int.mul_pos hs hs, ?_⟩
  simp only [raum, sk, ← Int.mul_add]
  ac_rfl

-- Summen über beliebige endliche Listen. Wiederholte Punkte zählen mehrfach.
def X (p : Punkt) := q p.1
def Y (p : Punkt) := q p.2.1
def Z (p : Punkt) := q p.2.2
def XY (p : Punkt) := ebene p.1 p.2.1
def YZ (p : Punkt) := ebene p.2.1 p.2.2
def XZ (p : Punkt) := ebene p.1 p.2.2
def R2 (p : Punkt) := raum p.1 p.2.1 p.2.2

def summe (f : Punkt → Int) : List Punkt → Int
  | [] => 0
  | p :: ps => f p + summe f ps

theorem summen (ps : List Punkt) :
    summe XY ps = summe X ps + summe Y ps ∧
    summe YZ ps = summe Y ps + summe Z ps ∧
    summe XZ ps = summe X ps + summe Z ps ∧
    summe R2 ps = summe X ps + summe Y ps + summe Z ps := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    simp only [summe, XY, YZ, XZ, R2, X, Y, Z, ebene, raum] at *
    obtain ⟨a,b,c,d⟩ := ih
    exact ⟨by omega, by omega, by omega, by omega⟩

-- Auch bei ungleichen Achsensummen ist der Mittelwert über die drei Ebenen
-- doppelt so groß wie der Mittelwert über die drei Achsen.
theorem mittelwerte (ps : List Punkt) :
    gleich (summe X ps + summe Y ps + summe Z ps) 3 (summe R2 ps) 3 ∧
    gleich (summe XY ps + summe YZ ps + summe XZ ps) 3 (2*summe R2 ps) 3 := by
  obtain ⟨a,b,c,d⟩ := summen ps
  exact ⟨⟨by decide, by decide, by omega⟩, ⟨by decide, by decide, by omega⟩⟩

theorem sternSummen (ps : List Punkt) :
    summe (fun p => sechs p.1 p.2.1 p.2.2) ps = 2*summe R2 ps ∧
    summe (fun p => zwoelf p.1 p.2.1 p.2.2) ps = 8*summe R2 ps ∧
    summe (fun p => acht p.1 p.2.1 p.2.2) ps = 8*summe R2 ps := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    obtain ⟨a,b,c⟩ := ih
    obtain ⟨u,v,w⟩ := stern p.1 p.2.1 p.2.2
    simp only [summe, a,b,c,u,v,w, Int.mul_add]
    exact ⟨rfl,rfl,rfl⟩

-- Das Verhältnis 1 zu 2 zu 3 gilt überall genau bei gleichen Achsensummen.
-- Bei leerer Liste oder lauter Nullpunkten bleibt nur die Gleichung 0 = 0.
theorem einsZweiDrei (ps : List Punkt) :
    (summe X ps = summe Y ps ∧ summe Y ps = summe Z ps) ↔
    (summe XY ps = 2*summe X ps ∧ summe YZ ps = 2*summe X ps ∧
     summe XZ ps = 2*summe X ps ∧ summe R2 ps = 3*summe X ps) := by
  obtain ⟨a,b,c,d⟩ := summen ps
  constructor
  · rintro ⟨u,v⟩
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rintro ⟨u,v,_,_⟩
    exact ⟨by omega, by omega⟩

-- Ein zentriertes Gegenpaar reicht dafür nicht aus.
theorem gegenbeispiel :
    let ps : List Punkt := [(1,0,0),(-1,0,0)]
    summe X ps = 2 ∧ summe Y ps = 0 ∧ summe Z ps = 0 ∧
    summe XY ps = 2 ∧ summe YZ ps = 0 ∧ summe XZ ps = 2 ∧
    summe R2 ps = 2 ∧ summe R2 ps ≠ 3*summe X ps := by decide

#print axioms festerBezug
#print axioms ergaenzung
#print axioms rueckweg
#print axioms gegenpaar
#print axioms diagonalen
#print axioms ebeneVier
#print axioms stern
#print axioms messwert
#print axioms umrechnung
#print axioms summen
#print axioms mittelwerte
#print axioms sternSummen
#print axioms einsZweiDrei
#print axioms gegenbeispiel
end Projektion
