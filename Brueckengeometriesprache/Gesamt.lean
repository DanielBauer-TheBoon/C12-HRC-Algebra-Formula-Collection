import Formsprache

/- Die Referenzliste entsteht unabhängig von Tabellenquelle.py. Sie benutzt die
   Geometrie, Ringdaten, Graphen und Reste aus Vergleich.lean. Reihenfolge,
   Kennungen, rationale Sollwerte und berechnete Werte werden zugleich geprüft. -/
namespace Gesamt
open Grundalgebra Sprachtabelle Vergleich
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

abbrev Referenz := String × Int × Int

def referenz : List Referenz :=
  let d := det 2 1 1 (-1)
  let dx := det 5 1 1 (-1)
  let dy := det 2 5 1 1
  let a := (port 3).1
  let b := (port 3).2
  let zaehler := summe dreiecke
  let n := 2 * (6 : Int)^2
  let m := (4503599627370496 : Int)
  let q := Int.ofNat (schritt 11 0).1
  [("B01.a",6*4-8*3,8*4), ("B01.b",6*3,8*2),
   ("B02.a",q,1), ("B02.b",q,12), ("B03.a",vierZeilen,72),
   ("B04.a",a,1), ("B04.b",b,1), ("B04.c",summe (List.replicate 12 (a+b)),1),
   ("K01.a",1+2,10), ("K01.b",3*m-10*1351079888211149,10*m),
   ("K02.a",1^2+2^2,1),
   ("K03.a",-dx,-d), ("K03.b",-dy,-d),
   ("K03.c",-(2*dx+dy-5*d),-d), ("K03.d",-(dx-dy-d),-d),
   ("K04.a",horner 3 2,2^2), ("K04.b",3^2-2*2^2,2^2),
   ("K04.c",horner 1 1,1), ("K04.d",horner 2 1,1),
   ("K05.a",zaehler,n), ("K05.b",zaehler-3*n,n),
   ("K06.a",summe oktanten,6),
   ("K07.a",ringSumme laplace,12), ("K07.b",laplace 0,1),
   ("K07.c",laplace 1,1), ("K07.d",wechselSumme laplace,12),
   ("K08.a",links,4^3), ("K08.b",trapez,2*4^3),
   ("K08.c",3*links-4^3,3*4^3), ("K08.d",3*trapez-2*4^3,6*4^3),
   ("K09.a",2,2-(-1)), ("K09.b",4-2+1,4), ("K09.c",(-1)^3*2,2^3*(2-(-1))),
   ("K10.a",Int.ofNat (vor 6),1), ("K10.b",Int.ofNat (zurueck 4),1),
   ("K11.a",Int.ofNat kanten.length,1),
   ("K12.a",reste.getD 0 0,1), ("K12.b",reste.getD 1 0,1), ("K12.c",reste.getD 2 0,1)]

abbrev Auswertung := Probe → Option Q
def normal (p : Probe) := direkt p.env p.ausdruck
def gelesen (p : Probe) := Formsprache.uebertragen p.env (Formsprache.schreibe p.ausdruck)

def paarweise (f : Auswertung) : List Probe → List Referenz → Bool
  | [], [] => true
  | p :: ps, (i,z,n) :: rs =>
      p.id == i && decide (0 < n) &&
      (p.ziel.num * n == z * Int.ofNat p.ziel.den) &&
      trifft (f p) p.ziel && paarweise f ps rs
  | _, _ => false

theorem direktvergleich : paarweise normal alle referenz = true := by decide

theorem gesamtvergleich : paarweise gelesen alle referenz = true := by
  have h : gelesen = normal := by
    funext p
    exact Formsprache.durchlauf p.env p.ausdruck
  rw [h]
  exact direktvergleich

/-- Ein falsches Verfahren mit dazu passendem falschem Sollwert. -/
def gegenprobe : Bool :=
  let abweichend : Q := ⟨1,3,by decide⟩
  let falsch := alle.map fun p =>
    if p.id == "K04.a" then {p with ausdruck := .konst abweichend, ziel := abweichend}
    else p
  falsch.all (fun p => trifft (gelesen p) p.ziel) && !(paarweise gelesen falsch referenz)

#print axioms direktvergleich
#print axioms gesamtvergleich
end Gesamt
