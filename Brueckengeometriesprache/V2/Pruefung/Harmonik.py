"""HRC-Q · Gegenprobe der harmonischen Blockauswahl im C12-Ring.

Aufruf mit Python ab 3.10 ohne Zusatzpakete: python3 Harmonik.py
Grundlage: Daniel Bauer, HRC/C12 · Die komplette Operatorenlogik v1.1,
16.12.2026, Seiten 13, 14 und 17. Koeffizienten von Seite 14 abgetippt.
Der Test betrifft rationale Ringfelder und eine Ortsmaske. Die Auswahl von
Frequenzblöcken ist keine Auswahl räumlicher Flächen oder Volumenzellen.
Zwei gleich behandelte Kanäle sind zwei Kopien der skalaren Rechnung.
"""
from fractions import Fraction
from itertools import product
from math import gcd

N = 12
kurz = {
    1: (1,),
    2: (1,-1),
    3: (2,-1,-1),
    4: (2,0,-2,0),
    6: (2,1,-1,-2,-1,1),
    12: (4,0,2,0,-2,0,-4,0,-2,0,2,0),
}
d = tuple(kurz)
null = (0,)*N
einheit = (1,) + (0,)*(N-1)
def mal(c,x):
    return tuple(c*t for t in x)

def plus(*xs):
    return tuple(map(sum,zip(*xs,strict=True))) if xs else null

def falte(x,y):
    # Koeffizienten des Produkts zweier Polynome in C mit C hoch 12 gleich I.
    return tuple(sum(x[j]*y[(i-j)%N] for j in range(N)) for i in range(N))

def bild(x,j):
    # Wirkung auf den Einheitsimpuls an j, mit (Cq)_i = q_(i+1).
    return tuple(x[(j-i)%N] for i in range(N))

def rang(x):
    # Rationale Zeilenreduktion der 12 × 12-Matrix, unabhängig von der Spur.
    a = [list(map(Fraction,row)) for row in zip(*(bild(x,j) for j in range(N)))]
    r = 0
    for j in range(N):
        p = next((i for i in range(r,N) if a[i][j]),None)
        if p is None:
            continue
        a[r],a[p] = a[p],a[r]
        for i in range(r+1,N):
            if a[i][j]:
                q = a[i][j]/a[r][j]
                a[i] = [u-q*v for u,v in zip(a[i],a[r])]
        r += 1
    return r

def ort(x):
    return tuple(v if i%3==0 else 0 for i,v in enumerate(x))

def auswahl(s):
    return '{'+','.join(map(str,sorted(s)))+'}'

def main():
    if not __debug__:
        raise RuntimeError('Python ohne -O starten')
    # Projektorkerne als Zähler mit gemeinsamem Nenner 12.
    p = {b: kurz[b]*(N//b) for b in d}
    ident = mal(N,einheit)
    assert plus(*p.values()) == ident
    assert all(x == x[:1]+x[:0:-1] for x in p.values())
    for i,j in product(d,repeat=2):
        assert falte(p[i],p[j]) == (mal(N,p[i]) if i==j else null)
    R = {b: rang(x) for b,x in p.items()}
    assert R == {1:1,2:1,3:2,4:2,6:2,12:4}
    for b in d:
        assert R[b] == sum(N//gcd(N,k) == b for k in range(N))
    assert sum(R.values()) == N
    print('Block und Rang',sorted(R.items()),'| Rangsumme 12 | 36 Produkte korrekt')
    # Der Ringoperator auf Seite 13 wird hier H genannt, A und B sind Blockmengen.
    H = (3,-1)+(0,)*9+(-1,)
    for b,c in {1:1,2:5,3:4,4:3,6:2}.items():
        assert falte(H,p[b]) == mal(c,p[b])
    assert falte(plus(falte(H,H),mal(-6,H),mal(6,einheit)),p[12]) == null
    print('Wirkung des Ringoperators | 5 skalare Blöcke und Blockpolynom bei d=12 korrekt')
    P = {}
    for m in range(64):
        s = frozenset(b for i,b in enumerate(d) if m & (1<<i))
        P[s] = plus(*(p[b] for b in sorted(s)))
        assert rang(P[s]) == sum(R[b] for b in s)
    assert len(set(P.values())) == 64
    for a,b in product(P,repeat=2):
        assert falte(P[a],P[b]) == mal(N,P[a & b])
        assert plus(P[a],P[b],mal(-1,P[a & b])) == P[a | b]
    print('4096 geordnete Paare | Produkt ergibt Schnitt | Summe abzüglich Schnitt ergibt Vereinigung')
    a,b = frozenset((1,3)),frozenset((3,4))
    fall = [a,b,a & b,a | b]
    assert [rang(P[s]) for s in fall] == [3,4,2,5]
    print('A, B, Schnitt, Vereinigung | '+' | '.join(f'{auswahl(s)} Rang {rang(P[s])}' for s in fall))
    # Die vollständige Operatorgleichheit wird an sämtlichen 12 Basisimpulsen geprüft.
    passt = []
    for s,kern in P.items():
        vertauscht = all(ort(bild(kern,j)) == (bild(kern,j) if j%3==0 else null)
                         for j in range(N))
        assert vertauscht == (ort(kern)==kern)
        assert vertauscht == all((i in s)==(j in s) for i,j in [(1,3),(2,6),(4,12)])
        if vertauscht:
            passt.append(s)
        else:
            assert ort(bild(kern,0)) != bild(kern,0)
    assert len(passt)==8 and a in passt and b not in passt
    print('Ortsmaske {0,3,6,9} | 8 Auswahlen vertauschen | 56 hängen von der Reihenfolge ab')
    print('Verträgliche Blockmengen | '+' '.join(auswahl(s) for s in passt))
    # Bei B = {3,4} zeigt Platz 1 die Differenz am Impuls e0.
    vorher = Fraction(bild(P[b],0)[1],N)
    nachher = Fraction(ort(bild(P[b],0))[1],N)
    assert (vorher,nachher)==(Fraction(-1,12),0)
    print(f'B am Impuls e0, Wert an Platz 1 | Maske zuerst {vorher} | Maske zuletzt {nachher}')
    print('PASS_SCOPED | Spektrale Blockauswahl im Ring, keine räumliche Flächenmessung')

if __name__ == '__main__':
    main()
