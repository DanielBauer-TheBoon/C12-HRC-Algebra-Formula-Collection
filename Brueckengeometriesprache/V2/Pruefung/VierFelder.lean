import Std
namespace VierFelder
/- Die 12 übrigen Stellen werden vorab abgezogen. Restplätze sind
   (0,0), (0,1), (0,2) und (3,0). Gemeinsamer positiver Nenner.
   Ergebnis verdoppelt, also kein Runden und keine Ganzzahldivision. -/
def bild (a b c d : Int) := (a+b+c+d,-a-b+c-d,a+b+c-d,a+d)
def doppelt (s x y r : Int) := (2*r-s+y,s-2*r-x,s+x,s-y)
theorem direkt (a b c d : Int) :
    let (s,x,y,r) := bild a b c d
    doppelt s x y r = (2*a,2*b,2*c,2*d) := by
  simp only [bild,doppelt,Prod.mk.injEq]
  exact ⟨by omega,by omega,by omega,by omega⟩
theorem eindeutig (a b c d i j k l : Int) (h : bild a b c d = bild i j k l) :
    (a,b,c,d) = (i,j,k,l) := by
  simp only [bild,Prod.mk.injEq] at *
  exact ⟨by omega,by omega,by omega,by omega⟩
theorem probe : bild 18 16 18 18 = (70,-34,34,36) ∧
    doppelt 70 (-34) 34 36 = (36,32,36,36) := by decide
#print axioms direkt
#print axioms eindeutig
#print axioms probe
end VierFelder
