"""Anschluss an volle erste Zelle A, gemeinsame Koordinaten, fester Maßstab.
Zweite Zelle B ist eine beliebige randabgeschlossene Teilbelegung rechts daneben.
Aufruf python3 Anschluss.py Alpha
"""
from Wuerfel import katalog
from collections import Counter
from itertools import product
from fractions import Fraction as Q

def pruefe(d):
    k=katalog(d)
    def adressen(x):
        return tuple(tuple(2*(x if j==0 else 0)+{'0':0,'*':1,'1':2}[v] for j,v in enumerate(w)) for w in k.worte)
    A=frozenset(adressen(0))
    rechts=adressen(1)
    naht=A.intersection(rechts)
    assert len(naht)==3**(d-1)
    def rand(V):
        return frozenset(y for x in V for y in product(*[(i-1,i,i+1) if i%2 else (i,) for i in x]))
    def lese(U,J):
        return (U-A)|J
    daten=Counter()
    offen=Counter()
    for bits in k.teile:
        B=frozenset(x for i,x in enumerate(rechts) if bits>>i&1)
        assert rand(B)==B
        J=A&B
        U=A|B
        assert J<=naht and lese(U,J)==B
        assert len(U)==len(A)+len(B)-len(J)
        V=U-A
        zwingend=rand(V)
        rest=J-zwingend
        assert zwingend|rest==B
        assert (not rest)==(B==zwingend)
        daten[V]+=1
        if not rest:offen[V]+=1
    assert set(daten)==set(offen) and set(offen.values())=={1}
    print(d,'D | B',len(k.teile),'| Vereinigungen',len(daten),'| eindeutige',sum(n==1 for n in daten.values()),
          '| mehrdeutige',sum(n>1 for n in daten.values()),'| max. B für gleiches U',max(daten.values()),
          '| fehlerhafte Rückwege mit Schnitt bzw. Rest 0')
    print('Vollanschluss | A',len(A),'B',len(rechts),'J',len(naht),'U',len(A|set(rechts)))
for d in (1,2,3):pruefe(d)
for a,b,s in product(range(-4,5),range(-4,5),[Q(1,2),Q(1),Q(2),-Q(1,2),-Q(1),-Q(2)]):
    c=a+s*b
    assert (c-a)/s==b
print('486 signierte Skalierungen | 0 Fehler | PASS_SCOPED')

