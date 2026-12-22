import GEO_Quadraltrix16Map
import Block5_1.ExactValueBridge
import B6b.PortBridge
namespace Werk
open GeometryGrammarV01
abbrev Q := QFrac
def q (n : Int) (d : Nat := 1) (h : 0 < d := by decide) : Q := ⟨n,⟨d,h⟩⟩
def raw (x : Q) : B6b.DIC.RawFraction := ⟨x.numerator,⟨x.denominator.val,x.denominator.property⟩⟩
def dif (x y : Q) := B6b.DIC.differenceNumerator (raw x) (raw y)
def add := Block5_1.qfracAdd
def sub := Block5_1.qfracSub
def mul := GeometryGrammarV01.qfracMul
def sq (x : Q) := mul x x
def addList (xs : List Q) := xs.foldl add (q 0)
abbrev P := Int × Int
def ring : List P := [(6,0),(5,3),(3,5),(0,6),(-3,5),(-5,3),(-6,0),(-5,-3),(-3,-5),(0,-6),(3,-5),(5,-3)]
def fiber : Block3_6.Fiber24 := fun (i,b) => let p := ring.get! i.val; if b.val=0 then p.1 else p.2
def point (k : Nat) : P := let j : Fin 12 := ⟨k%12,Nat.mod_lt _ (by decide)⟩; (fiber (j,0),fiber (j,1))
def cross (p r : P) := p.1*r.2-p.2*r.1
def detK (k : Nat) := cross (point k) (point (k+1))
def edge2 (k : Nat) := let p:=point k; let r:=point (k+1); (p.1-r.1)^2+(p.2-r.2)^2
def row (k:Nat) : QuadraltrixRow4 := ⟨detK k,detK (k+1),detK (k+2),0⟩
def sectors : Quadraltrix16 := ⟨row 0,row 3,row 6,row 9,⟨72,by decide⟩⟩
def sumrow (r : QuadraltrixRow4) := r.a+r.b+r.c+r.d
def disc : Q := ⟨sumrow sectors.row0+sumrow sectors.row1+sumrow sectors.row2+sumrow sectors.row3,sectors.denominator⟩
def half (x : Q) := mul (q 1 2) x
def third (x : Q) := mul (q 1 3) x
end Werk
