"""Direktprobe des gemeinsamen räumlichen Trägers. Python 3.10+."""
from itertools import product, permutations
from fractions import Fraction as Q
import sys
if not __debug__:raise SystemExit('Python ohne -O starten')
def zellen(ecke):
    return set(product(*[(2*x,2*x+1,2*x+2) for x in ecke]))
def groessen(f):
    return tuple(sum(sum(i%2 for i in v)==d for v in f) for d in range(4))
F=zellen((0,0,0))
for versatz,gem in [((1,0,0),(4,4,1,0)),((1,1,0),(2,1,0,0)),((1,1,1),(1,0,0,0)),((2,0,0),(0,0,0,0))]:
    G=zellen(versatz)
    assert groessen(F&G)==gem and len(F|G)==54-sum(gem)
    print('Versatz',versatz,'| Schnitt nach Dimensionen',gem,'| Vereinigung',len(F|G))
assert groessen(F|zellen((1,0,0)))==(12,20,11,2)
assert (6+6-2)==10
for a,b in product([Q(i,4) for i in range(13)],repeat=2):
    rest=a-b
    assert a+b-2*min(a,b)==abs(rest)
    assert (rest==0)==(a==b)
    assert max(a,b)==a+b-min(a,b)
print('169 Gewichtspaare auf derselben Naht | 1 − 1 = 0 | 1 − 3/4 = 1/4')
# Der Normalanteil darf nur einmal, in festem Rahmen, entfernt werden.
for i in product(range(-4,5),repeat=3):
    for a,b,c in permutations(i):
        assert (a*a+b*b)+(a*a+c*c)-a*a==sum(x*x for x in i)
print('3 Achsen im gleichen Rahmen | zwei Ebenen ergeben nach Abzug der gemeinsamen Achse den Raumwert')
print('PASS_SCOPED')
