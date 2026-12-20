"""Die neue Leseregel als Ausdrücke der Alpha, unabhängig aus Text und Bits zurücklesen."""
import sys
from itertools import product
from fractions import Fraction as Q
sys.path.insert(0,sys.argv[1])
from Tabellenquelle import lese
from Gegenrechnung import schrift, binaer
def probe(w,paar,soll):
    wert,_,bits=lese(w,paar)
    t=schrift(w,paar)
    assert t==binaer(bits,paar) and t[0]==wert==soll
    return wert
for a,b in product(map(Q,[0,1]),repeat=2):
    m=probe('<1 <2 & + >',(a,b),a+b)
    j=Q(m==2)
    u=Q(m>0)
    assert u+j==m
    probe('<2 <1 & − >',(a,m),b)
    print('Belegung',int(a),int(b),'→',int(m),'→',int(b))
for a,b in product([Q(i,4) for i in range(-12,13)],repeat=2):
    c=probe('<1 3 4 & ÷ > <2 & × > & − >',(a,b),a-Q(3,4)*b)
    probe('<1 <2 & − > 4 & × > 3 & ÷ >',(a,c),b)
print('Alpha | 4 binäre Paare und 625 rationale Gewichtspaare | Hin- und Rückweg | Text und Bits stimmen')
