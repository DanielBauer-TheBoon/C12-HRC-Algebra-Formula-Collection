import Schrift
import Binaer
open Grundalgebra
namespace Sprachtabelle
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
def umgebung (x y : Q) : Belegung := fun i => if i == 0 then x else y
def trifft (o : Option Q) (q : Q) : Bool := match o with | none => false | some v => gleich v q
structure Probe where
  id : String
  args : String
  ausdruck : Term
  ziel : Q
  env : Belegung

def pB01_a : Probe := ⟨"B01.a", "_", (.bin .minus (.bin .geteilt (.konst (ganz (6))) (.konst (ganz (8)))) (.bin .geteilt (.konst (ganz (3))) (.konst (ganz (4))))), ⟨(0),1,by decide⟩, umgebung ⟨(0),1,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pB01_a_wert : trifft (direkt pB01_a.env pB01_a.ausdruck) pB01_a.ziel = true := by decide

def pB01_b : Probe := ⟨"B01.b", "_", (.bin .geteilt (.bin .geteilt (.konst (ganz (6))) (.konst (ganz (8)))) (.bin .geteilt (.konst (ganz (2))) (.konst (ganz (3))))), ⟨(9),8,by decide⟩, umgebung ⟨(0),1,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pB01_b_wert : trifft (direkt pB01_b.env pB01_b.ausdruck) pB01_b.ziel = true := by decide

def pB02_a : Probe := ⟨"B02.a", "11", (.bin .minus (.bin .plus (.var 0) (.konst (ganz (3)))) (.konst (ganz (12)))), ⟨(2),1,by decide⟩, umgebung ⟨(11),1,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pB02_a_wert : trifft (direkt pB02_a.env pB02_a.ausdruck) pB02_a.ziel = true := by decide

def pB02_b : Probe := ⟨"B02.b", "11", (.bin .geteilt (.bin .minus (.bin .plus (.var 0) (.konst (ganz (3)))) (.konst (ganz (12)))) (.konst (ganz (12)))), ⟨(1),6,by decide⟩, umgebung ⟨(11),1,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pB02_b_wert : trifft (direkt pB02_b.env pB02_b.ausdruck) pB02_b.ziel = true := by decide

def pB03_a : Probe := ⟨"B03.a", "_", (.bin .geteilt (.bin .mal (.bin .plus (.bin .plus (.bin .plus (.konst (ganz (18))) (.konst (ganz (16)))) (.konst (ganz (18)))) (.konst (ganz (0)))) (.konst (ganz (4)))) (.konst (ganz (72)))), ⟨(26),9,by decide⟩, umgebung ⟨(0),1,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pB03_a_wert : trifft (direkt pB03_a.env pB03_a.ausdruck) pB03_a.ziel = true := by decide

def pB04_a : Probe := ⟨"B04.a", "3", (.bin .geteilt (.bin .mal (.konst (ganz (4))) (.var 0)) (.konst (ganz (2)))), ⟨(6),1,by decide⟩, umgebung ⟨(3),1,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pB04_a_wert : trifft (direkt pB04_a.env pB04_a.ausdruck) pB04_a.ziel = true := by decide

def pB04_b : Probe := ⟨"B04.b", "3", (.bin .geteilt (.bin .mal (.konst (ganz (-4))) (.var 0)) (.konst (ganz (2)))), ⟨(-6),1,by decide⟩, umgebung ⟨(3),1,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pB04_b_wert : trifft (direkt pB04_b.env pB04_b.ausdruck) pB04_b.ziel = true := by decide

def pB04_c : Probe := ⟨"B04.c", "6,-6", (.bin .mal (.bin .plus (.var 0) (.var 1)) (.konst (ganz (12)))), ⟨(0),1,by decide⟩, umgebung ⟨(6),1,by decide⟩ ⟨(-6),1,by decide⟩⟩
theorem pB04_c_wert : trifft (direkt pB04_c.env pB04_c.ausdruck) pB04_c.ziel = true := by decide

def pK01_a : Probe := ⟨"K01.a", "1/10,1/5", (.bin .plus (.var 0) (.var 1)), ⟨(3),10,by decide⟩, umgebung ⟨(1),10,by decide⟩ ⟨(1),5,by decide⟩⟩
theorem pK01_a_wert : trifft (direkt pK01_a.env pK01_a.ausdruck) pK01_a.ziel = true := by decide

def pK01_b : Probe := ⟨"K01.b", "3/10,1351079888211149/4503599627370496", (.bin .minus (.var 0) (.var 1)), ⟨(-1),22517998136852480,by decide⟩, umgebung ⟨(3),10,by decide⟩ ⟨(1351079888211149),4503599627370496,by decide⟩⟩
theorem pK01_b_wert : trifft (direkt pK01_b.env pK01_b.ausdruck) pK01_b.ziel = true := by decide

def pK02_a : Probe := ⟨"K02.a", "1,2", (.bin .plus (.bin .mal (.var 0) (.var 0)) (.bin .mal (.var 1) (.var 1))), ⟨(5),1,by decide⟩, umgebung ⟨(1),1,by decide⟩ ⟨(2),1,by decide⟩⟩
theorem pK02_a_wert : trifft (direkt pK02_a.env pK02_a.ausdruck) pK02_a.ziel = true := by decide

def pK03_a : Probe := ⟨"K03.a", "_", (.bin .geteilt (.bin .minus (.bin .mal (.konst (ganz (5))) (.konst (ganz (-1)))) (.bin .mal (.konst (ganz (1))) (.konst (ganz (1))))) (.bin .minus (.bin .mal (.konst (ganz (2))) (.konst (ganz (-1)))) (.bin .mal (.konst (ganz (1))) (.konst (ganz (1)))))), ⟨(2),1,by decide⟩, umgebung ⟨(0),1,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pK03_a_wert : trifft (direkt pK03_a.env pK03_a.ausdruck) pK03_a.ziel = true := by decide

def pK03_b : Probe := ⟨"K03.b", "_", (.bin .geteilt (.bin .minus (.bin .mal (.konst (ganz (2))) (.konst (ganz (1)))) (.bin .mal (.konst (ganz (5))) (.konst (ganz (1))))) (.bin .minus (.bin .mal (.konst (ganz (2))) (.konst (ganz (-1)))) (.bin .mal (.konst (ganz (1))) (.konst (ganz (1)))))), ⟨(1),1,by decide⟩, umgebung ⟨(0),1,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pK03_b_wert : trifft (direkt pK03_b.env pK03_b.ausdruck) pK03_b.ziel = true := by decide

def pK03_c : Probe := ⟨"K03.c", "2,1", (.bin .minus (.bin .plus (.bin .mal (.konst (ganz (2))) (.var 0)) (.var 1)) (.konst (ganz (5)))), ⟨(0),1,by decide⟩, umgebung ⟨(2),1,by decide⟩ ⟨(1),1,by decide⟩⟩
theorem pK03_c_wert : trifft (direkt pK03_c.env pK03_c.ausdruck) pK03_c.ziel = true := by decide

def pK03_d : Probe := ⟨"K03.d", "2,1", (.bin .minus (.bin .minus (.var 0) (.var 1)) (.konst (ganz (1)))), ⟨(0),1,by decide⟩, umgebung ⟨(2),1,by decide⟩ ⟨(1),1,by decide⟩⟩
theorem pK03_d_wert : trifft (direkt pK03_d.env pK03_d.ausdruck) pK03_d.ziel = true := by decide

def pK04_a : Probe := ⟨"K04.a", "3/2", (.bin .minus (.bin .mal (.var 0) (.var 0)) (.konst (ganz (2)))), ⟨(1),4,by decide⟩, umgebung ⟨(3),2,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pK04_a_wert : trifft (direkt pK04_a.env pK04_a.ausdruck) pK04_a.ziel = true := by decide

def pK04_b : Probe := ⟨"K04.b", "3/2", (.bin .minus (.bin .mal (.bin .plus (.bin .mal (.konst (ganz (1))) (.var 0)) (.konst (ganz (0)))) (.var 0)) (.konst (ganz (2)))), ⟨(1),4,by decide⟩, umgebung ⟨(3),2,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pK04_b_wert : trifft (direkt pK04_b.env pK04_b.ausdruck) pK04_b.ziel = true := by decide

def pK04_c : Probe := ⟨"K04.c", "1", (.bin .minus (.bin .mal (.var 0) (.var 0)) (.konst (ganz (2)))), ⟨(-1),1,by decide⟩, umgebung ⟨(1),1,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pK04_c_wert : trifft (direkt pK04_c.env pK04_c.ausdruck) pK04_c.ziel = true := by decide

def pK04_d : Probe := ⟨"K04.d", "2", (.bin .minus (.bin .mal (.var 0) (.var 0)) (.konst (ganz (2)))), ⟨(2),1,by decide⟩, umgebung ⟨(2),1,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pK04_d_wert : trifft (direkt pK04_d.env pK04_d.ausdruck) pK04_d.ziel = true := by decide

def pK05_a : Probe := ⟨"K05.a", "_", (.bin .geteilt (.bin .mal (.bin .plus (.bin .plus (.bin .minus (.bin .mal (.konst (ganz (6))) (.konst (ganz (3)))) (.bin .mal (.konst (ganz (0))) (.konst (ganz (5))))) (.bin .minus (.bin .mal (.konst (ganz (5))) (.konst (ganz (5)))) (.bin .mal (.konst (ganz (3))) (.konst (ganz (3)))))) (.bin .minus (.bin .mal (.konst (ganz (3))) (.konst (ganz (6)))) (.bin .mal (.konst (ganz (5))) (.konst (ganz (0)))))) (.konst (ganz (4)))) (.konst (ganz (72)))), ⟨(26),9,by decide⟩, umgebung ⟨(0),1,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pK05_a_wert : trifft (direkt pK05_a.env pK05_a.ausdruck) pK05_a.ziel = true := by decide

def pK05_b : Probe := ⟨"K05.b", "26/9", (.bin .minus (.var 0) (.konst (ganz (3)))), ⟨(-1),9,by decide⟩, umgebung ⟨(26),9,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pK05_b_wert : trifft (direkt pK05_b.env pK05_b.ausdruck) pK05_b.ziel = true := by decide

def pK06_a : Probe := ⟨"K06.a", "_", (.bin .geteilt (.bin .plus (.bin .plus (.bin .plus (.bin .plus (.bin .plus (.bin .plus (.bin .plus (.konst (ganz (1))) (.konst (ganz (1)))) (.konst (ganz (1)))) (.konst (ganz (1)))) (.konst (ganz (1)))) (.konst (ganz (1)))) (.konst (ganz (1)))) (.konst (ganz (1)))) (.konst (ganz (6)))), ⟨(4),3,by decide⟩, umgebung ⟨(0),1,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pK06_a_wert : trifft (direkt pK06_a.env pK06_a.ausdruck) pK06_a.ziel = true := by decide

def pK07_a : Probe := ⟨"K07.a", "1,-1", (.bin .geteilt (.bin .mal (.bin .plus (.var 0) (.var 1)) (.konst (ganz (6)))) (.konst (ganz (12)))), ⟨(0),1,by decide⟩, umgebung ⟨(1),1,by decide⟩ ⟨(-1),1,by decide⟩⟩
theorem pK07_a_wert : trifft (direkt pK07_a.env pK07_a.ausdruck) pK07_a.ziel = true := by decide

def pK07_b : Probe := ⟨"K07.b", "1,-1", (.bin .minus (.bin .minus (.bin .mal (.konst (ganz (2))) (.var 0)) (.var 1)) (.var 1)), ⟨(4),1,by decide⟩, umgebung ⟨(1),1,by decide⟩ ⟨(-1),1,by decide⟩⟩
theorem pK07_b_wert : trifft (direkt pK07_b.env pK07_b.ausdruck) pK07_b.ziel = true := by decide

def pK07_c : Probe := ⟨"K07.c", "-1,1", (.bin .minus (.bin .minus (.bin .mal (.konst (ganz (2))) (.var 0)) (.var 1)) (.var 1)), ⟨(-4),1,by decide⟩, umgebung ⟨(-1),1,by decide⟩ ⟨(1),1,by decide⟩⟩
theorem pK07_c_wert : trifft (direkt pK07_c.env pK07_c.ausdruck) pK07_c.ziel = true := by decide

def pK07_d : Probe := ⟨"K07.d", "4,-4", (.bin .geteilt (.bin .mal (.bin .minus (.var 0) (.var 1)) (.konst (ganz (6)))) (.konst (ganz (12)))), ⟨(4),1,by decide⟩, umgebung ⟨(4),1,by decide⟩ ⟨(-4),1,by decide⟩⟩
theorem pK07_d_wert : trifft (direkt pK07_d.env pK07_d.ausdruck) pK07_d.ziel = true := by decide

def pK08_a : Probe := ⟨"K08.a", "_", (.bin .geteilt (.bin .plus (.bin .plus (.bin .plus (.bin .mal (.konst (ganz (0))) (.konst (ganz (0)))) (.bin .mal (.konst (ganz (1))) (.konst (ganz (1))))) (.bin .mal (.konst (ganz (2))) (.konst (ganz (2))))) (.bin .mal (.konst (ganz (3))) (.konst (ganz (3))))) (.konst (ganz (64)))), ⟨(7),32,by decide⟩, umgebung ⟨(0),1,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pK08_a_wert : trifft (direkt pK08_a.env pK08_a.ausdruck) pK08_a.ziel = true := by decide

def pK08_b : Probe := ⟨"K08.b", "_", (.bin .plus (.bin .geteilt (.bin .plus (.bin .plus (.bin .plus (.bin .mal (.konst (ganz (0))) (.konst (ganz (0)))) (.bin .mal (.konst (ganz (1))) (.konst (ganz (1))))) (.bin .mal (.konst (ganz (2))) (.konst (ganz (2))))) (.bin .mal (.konst (ganz (3))) (.konst (ganz (3))))) (.konst (ganz (64)))) (.bin .geteilt (.konst (ganz (1))) (.konst (ganz (8))))), ⟨(11),32,by decide⟩, umgebung ⟨(0),1,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pK08_b_wert : trifft (direkt pK08_b.env pK08_b.ausdruck) pK08_b.ziel = true := by decide

def pK08_c : Probe := ⟨"K08.c", "7/32", (.bin .minus (.var 0) (.bin .geteilt (.konst (ganz (1))) (.konst (ganz (3))))), ⟨(-11),96,by decide⟩, umgebung ⟨(7),32,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pK08_c_wert : trifft (direkt pK08_c.env pK08_c.ausdruck) pK08_c.ziel = true := by decide

def pK08_d : Probe := ⟨"K08.d", "11/32", (.bin .minus (.var 0) (.bin .geteilt (.konst (ganz (1))) (.konst (ganz (3))))), ⟨(1),96,by decide⟩, umgebung ⟨(11),32,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pK08_d_wert : trifft (direkt pK08_d.env pK08_d.ausdruck) pK08_d.ziel = true := by decide

def pK09_a : Probe := ⟨"K09.a", "-1/2", (.bin .geteilt (.konst (ganz (1))) (.bin .minus (.konst (ganz (1))) (.var 0))), ⟨(2),3,by decide⟩, umgebung ⟨(-1),2,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pK09_a_wert : trifft (direkt pK09_a.env pK09_a.ausdruck) pK09_a.ziel = true := by decide

def pK09_b : Probe := ⟨"K09.b", "-1/2", (.bin .plus (.bin .plus (.konst (ganz (1))) (.var 0)) (.bin .mal (.var 0) (.var 0))), ⟨(3),4,by decide⟩, umgebung ⟨(-1),2,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pK09_b_wert : trifft (direkt pK09_b.env pK09_b.ausdruck) pK09_b.ziel = true := by decide

def pK09_c : Probe := ⟨"K09.c", "-1/2", (.bin .geteilt (.bin .mal (.bin .mal (.var 0) (.var 0)) (.var 0)) (.bin .minus (.konst (ganz (1))) (.var 0))), ⟨(-1),12,by decide⟩, umgebung ⟨(-1),2,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pK09_c_wert : trifft (direkt pK09_c.env pK09_c.ausdruck) pK09_c.ziel = true := by decide

def pK10_a : Probe := ⟨"K10.a", "6", (.bin .minus (.bin .mal (.konst (ganz (3))) (.var 0)) (.bin .mal (.konst (ganz (2))) (.konst (ganz (7))))), ⟨(4),1,by decide⟩, umgebung ⟨(6),1,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pK10_a_wert : trifft (direkt pK10_a.env pK10_a.ausdruck) pK10_a.ziel = true := by decide

def pK10_b : Probe := ⟨"K10.b", "4", (.bin .minus (.bin .mal (.konst (ganz (5))) (.var 0)) (.bin .mal (.konst (ganz (2))) (.konst (ganz (7))))), ⟨(6),1,by decide⟩, umgebung ⟨(4),1,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pK10_b_wert : trifft (direkt pK10_b.env pK10_b.ausdruck) pK10_b.ziel = true := by decide

def pK11_a : Probe := ⟨"K11.a", "_", (.bin .geteilt (.bin .plus (.bin .plus (.bin .plus (.konst (ganz (3))) (.konst (ganz (3)))) (.konst (ganz (3)))) (.konst (ganz (3)))) (.konst (ganz (2)))), ⟨(6),1,by decide⟩, umgebung ⟨(0),1,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pK11_a_wert : trifft (direkt pK11_a.env pK11_a.ausdruck) pK11_a.ziel = true := by decide

def pK12_a : Probe := ⟨"K12.a", "0", (.bin .minus (.bin .mal (.konst (ganz (4))) (.var 0)) (.konst (ganz (2)))), ⟨(-2),1,by decide⟩, umgebung ⟨(0),1,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pK12_a_wert : trifft (direkt pK12_a.env pK12_a.ausdruck) pK12_a.ziel = true := by decide

def pK12_b : Probe := ⟨"K12.b", "1", (.bin .minus (.bin .mal (.konst (ganz (4))) (.var 0)) (.konst (ganz (2)))), ⟨(2),1,by decide⟩, umgebung ⟨(1),1,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pK12_b_wert : trifft (direkt pK12_b.env pK12_b.ausdruck) pK12_b.ziel = true := by decide

def pK12_c : Probe := ⟨"K12.c", "2", (.bin .minus (.bin .mal (.konst (ganz (4))) (.var 0)) (.konst (ganz (2)))), ⟨(6),1,by decide⟩, umgebung ⟨(2),1,by decide⟩ ⟨(0),1,by decide⟩⟩
theorem pK12_c_wert : trifft (direkt pK12_c.env pK12_c.ausdruck) pK12_c.ziel = true := by decide

def alle : List Probe := [pB01_a, pB01_b, pB02_a, pB02_b, pB03_a, pB04_a, pB04_b, pB04_c, pK01_a, pK01_b, pK02_a, pK03_a, pK03_b, pK03_c, pK03_d, pK04_a, pK04_b, pK04_c, pK04_d, pK05_a, pK05_b, pK06_a, pK07_a, pK07_b, pK07_c, pK07_d, pK08_a, pK08_b, pK08_c, pK08_d, pK09_a, pK09_b, pK09_c, pK10_a, pK10_b, pK11_a, pK12_a, pK12_b, pK12_c]

#print axioms pB01_a_wert
#print axioms pB01_b_wert
#print axioms pB02_a_wert
#print axioms pB02_b_wert
#print axioms pB03_a_wert
#print axioms pB04_a_wert
#print axioms pB04_b_wert
#print axioms pB04_c_wert
#print axioms pK01_a_wert
#print axioms pK01_b_wert
#print axioms pK02_a_wert
#print axioms pK03_a_wert
#print axioms pK03_b_wert
#print axioms pK03_c_wert
#print axioms pK03_d_wert
#print axioms pK04_a_wert
#print axioms pK04_b_wert
#print axioms pK04_c_wert
#print axioms pK04_d_wert
#print axioms pK05_a_wert
#print axioms pK05_b_wert
#print axioms pK06_a_wert
#print axioms pK07_a_wert
#print axioms pK07_b_wert
#print axioms pK07_c_wert
#print axioms pK07_d_wert
#print axioms pK08_a_wert
#print axioms pK08_b_wert
#print axioms pK08_c_wert
#print axioms pK08_d_wert
#print axioms pK09_a_wert
#print axioms pK09_b_wert
#print axioms pK09_c_wert
#print axioms pK10_a_wert
#print axioms pK10_b_wert
#print axioms pK11_a_wert
#print axioms pK12_a_wert
#print axioms pK12_b_wert
#print axioms pK12_c_wert
end Sprachtabelle
