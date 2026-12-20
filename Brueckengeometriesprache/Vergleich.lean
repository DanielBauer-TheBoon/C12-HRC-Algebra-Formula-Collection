import Std

/- Teil II der Mathematischen Formelsammlung, B01–B04 und K01–K12.
   Endliche Referenzfälle. Alle Bruchvergleiche prüfen positive Nenner. -/
namespace Vergleich

abbrev gleich (a b c d : Int) : Prop :=
  0 < b ∧ 0 < d ∧ a * d = c * b

-- a/b minus c/d, verglichen mit z/n.
abbrev delta (a b c d z n : Int) : Prop :=
  0 < b ∧ 0 < d ∧ gleich (a*d - c*b) (b*d) z n

def summe (xs : List Int) : Int := xs.foldl (· + ·) 0

theorem B01 :
    gleich 6 8 3 4 ∧ gleich (3*3) (4*2) 9 8 ∧
    gleich (6*3) (8*2) 9 8 ∧ delta 18 16 9 8 0 1 := by decide

def schritt (k : Fin 12) (b : Fin 2) : Nat × Fin 2 := ((k.val + 3) % 12, b)

theorem B02 :
    (∀ b : Fin 2, schritt 11 b = (2,b)) ∧
    (330 + 90 : Int) % 360 = 60 ∧
    gleich ((11+3) % 12) 12 1 6 ∧
    delta ((11+3) % 12) 12 ((330+90) % 360) 360 0 1 := by decide

def zeile : List Int := [18,16,18,0]
def vierZeilen := summe ((List.replicate 4 zeile).map summe)

theorem B03 :
    gleich (18+16+18) 72 13 18 ∧ gleich vierZeilen 72 26 9 ∧
    delta vierZeilen 72 (4*13) 18 0 1 ∧ delta vierZeilen 72 3 1 (-1) 9 := by decide

def port (n : Int) : Int × Int := (4*n / 2, -(4*n / 2))
def umnummerieren (k : Nat) := (5*k) % 12

theorem B04 :
    let ns := List.replicate 12 (3 : Int)
    ns.map (fun n => (4*n) % 2) = List.replicate 12 0 ∧
    gleich (4*3) 2 6 1 ∧ ns.map port = List.replicate 12 (6,-6) ∧
    summe ((ns.map port).map (fun p => p.1 + p.2)) = 0 ∧
    (∀ k : Fin 12, umnummerieren (umnummerieren k.val) = k.val) := by decide

-- Der Binär64-Vergleichswert ist die im Buch angegebene rationale Zahl.
theorem K01 :
    gleich (1*10+2*10) (10*10) (1+2) 10 ∧
    delta 30 100 3 10 0 1 ∧
    delta 30 100 1351079888211149 4503599627370496 (-1) 22517998136852480 := by
  decide

theorem K02 :
    gleich (1^2 + 2^2) (1^2) 5 1 ∧
    delta (1^2 + 2^2) 1 (1*1 + 2*2) 1 0 1 := by decide

def det (a b c d : Int) := a*d - b*c

-- Bei negativem D wechseln Zähler und Nenner gemeinsam das Vorzeichen.
theorem K03 :
    let d := det 2 1 1 (-1)
    let dx := det 5 1 1 (-1)
    let dy := det 2 5 1 1
    (d,dx,dy) = (-3,-6,-3) ∧ gleich (-dx) (-d) 2 1 ∧ gleich (-dy) (-d) 1 1 ∧
    2*dx + dy - 5*d = 0 ∧ dx - dy - d = 0 := by decide

-- Horner-Zähler zum Nenner n². Geprüft werden Werte, Vorzeichen und Breiten.
def horner (z n : Int) := (1*z + 0*n)*z - 2*n^2

theorem K04 :
    horner 1 1 = -1 ∧ horner 2 1 = 2 ∧ gleich (horner 3 2) (2^2) 1 4 ∧
    horner 1 1 < 0 ∧ 0 < horner 2 1 ∧ 0 < horner 3 2 ∧
    delta (horner 3 2) (2^2) (3^2 - 2*2^2) (2^2) 0 1 ∧
    delta 2 1 1 1 1 1 ∧ delta 3 2 1 1 1 2 := by decide

-- G01.05. Die nächste Vierteldrehung liefert jeweils den vierten Punkt.
def viertel (p : Int × Int) : Int × Int := (-p.2, p.1)
def polygon : List (Int × Int) :=
  let q : List (Int × Int) := [(6,0),(5,3),(3,5)]
  let r := q.map viertel
  let s := r.map viertel
  q ++ r ++ s ++ s.map viertel

def dreiecke := List.zipWith (fun p q => det p.1 p.2 q.1 q.2)
    polygon (polygon.rotateLeft 1)

theorem K05 :
    polygon.length = 12 ∧ dreiecke = (List.replicate 4 [18,16,18]).join ∧
    summe dreiecke = 208 ∧ gleich (summe dreiecke) (2*6^2) 26 9 ∧
    delta (summe dreiecke) (2*6^2) (12*1) (2*2) (-1) 9 ∧
    delta (summe dreiecke) (2*6^2) vierZeilen 72 0 1 := by decide

-- Die Determinante der drei vorzeichenbehafteten Achsen ist ihr Produkt.
def oktanten : List Int :=
  let vorzeichen : List Int := [-1,1]
  vorzeichen.bind fun x => vorzeichen.bind fun y => vorzeichen.map fun z =>
    Int.ofNat (x*y*z).natAbs

theorem K06 :
    oktanten = List.replicate 8 1 ∧ gleich (summe oktanten) 6 4 3 ∧
    delta (summe oktanten) 6 (2*2*1) 3 0 1 ∧
    gleich (6*summe oktanten) 6 (2^3) 1 := by decide

def gegen (k : Nat) : Int := (-1)^k
def laplace (k : Nat) : Int := 2*gegen k - gegen ((k+11)%12) - gegen ((k+1)%12)
def ringSumme (f : Nat → Int) := summe ((List.range 12).map f)
def wechselSumme (f : Nat → Int) := ringSumme (fun k => gegen k * f k)

theorem K07 :
    (∀ k : Fin 12, laplace k.val = 4*gegen k.val) ∧
    gleich (ringSumme gegen) 12 0 1 ∧ gleich (wechselSumme gegen) 12 1 1 ∧
    gleich (ringSumme laplace) 12 0 1 ∧ gleich (wechselSumme laplace) 12 4 1 := by
  decide

-- Vier Streifen. Linkssumme mit Nenner 4³, Trapezsumme mit Nenner 2·4³.
def links := summe ((List.range 4).map fun i => (Int.ofNat i)^2)
def trapez := summe ((List.range 4).map fun i => (Int.ofNat i)^2 + (Int.ofNat i+1)^2)

theorem K08 :
    gleich links (4^3) ((4-1)*(2*4-1)) (6*4^2) ∧
    gleich links (4^3) 7 32 ∧ gleich trapez (2*4^3) 11 32 ∧
    delta trapez (2*4^3) links (4^3) 1 (2*4) ∧
    delta links (4^3) 1 3 (-11) 96 ∧ delta trapez (2*4^3) 1 3 1 96 ∧
    3*links < 4^3 ∧ 2*4^3 < 3*trapez := by decide

theorem K09 :
    gleich 2 (2-(-1)) 2 3 ∧ gleich (4-2+1) 4 3 4 ∧
    delta 2 3 (4-2+1) 4 (-1) 12 ∧
    gleich ((-1)^3*2) (2^3*(2-(-1))) (-1) 12 := by decide

def vor (k : Nat) := 3*k % 7
def zurueck (j : Nat) := 5*j % 7

theorem K10 :
    (3*5 - 2*7 : Int) = 1 ∧ vor 6 = 4 ∧ zurueck 4 = 6 ∧
    (List.range 7).filter (fun k => vor k == 4) = [6] ∧
    (∀ k : Fin 7, zurueck (vor k.val) = k.val ∧ vor (zurueck k.val) = k.val) := by
  decide

-- Alle Nachbarn zählen und die strikte obere Dreiecksmatrix separat auslesen.
def knoten := List.range 4
def grade := knoten.map fun i => Int.ofNat (knoten.filter (fun j => i != j)).length
def kanten := knoten.bind fun i => (knoten.filter (fun j => i < j)).map (fun j => (i,j))

theorem K11 :
    grade = [3,3,3,3] ∧ kanten.length = 6 ∧
    gleich (summe grade) 2 (Int.ofNat kanten.length) 1 := by decide

def reste := (List.range 3).map fun i => 4 * Int.ofNat i - 2

theorem K12 :
    (0 : Int) < 1 ∧ (1 : Int) < 4 ∧ reste = [-2,2,6] ∧ reste.count 0 = 0 ∧
    (∀ i : Fin 3, ¬ gleich (Int.ofNat i.val) 2 1 4) := by decide

#print axioms B01
#print axioms B02
#print axioms B03
#print axioms B04
#print axioms K01
#print axioms K02
#print axioms K03
#print axioms K04
#print axioms K05
#print axioms K06
#print axioms K07
#print axioms K08
#print axioms K09
#print axioms K10
#print axioms K11
#print axioms K12
end Vergleich
