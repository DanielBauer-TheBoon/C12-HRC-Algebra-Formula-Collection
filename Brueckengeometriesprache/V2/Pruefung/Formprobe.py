"""Direkte Auslese, Rückweg und Verbund. Python 3.10+, keine Zusatzbibliotheken.
python3 Formprobe.py                  Beispiel
python3 Formprobe.py EigeneTafel.json Matrix aus 4 Zeilen zu 4 Ganzzahlen, Nenner positiv
"""
from itertools import product
from fractions import Fraction as Q
import sys,json
from pathlib import Path
INDICES=tuple(product(range(4),repeat=2))
FREI=((0,0),(0,1),(0,2),(3,0))
REST=tuple(p for p in INDICES if p not in FREI)
def feld(m):
    if len(m)!=4 or any(len(row)!=4 for row in m):raise ValueError("4 mal 4 erwartet")
    return {(i,j):Q(m[i][j]) for i,j in INDICES}
def lesewerte(f):
    def gewicht(i,j):
        return 1,(-1 if j<2 else 1),(1 if i<2 else -1),int(i in (0,3) and j in (0,3))-int(i in (1,2) and j in (1,2))
    return tuple(sum(gewicht(*p)[k]*v for p,v in f.items()) for k in range(4))
def packe(m):
    f=feld(m)
    return lesewerte(f),tuple(f[p] for p in REST)
def lies(bild,rest):
    if len(bild)!=4 or len(rest)!=12:raise ValueError('Vier Messwerte und zwölf Reststellen erwartet')
    f=dict(zip(REST,map(Q,rest)))
    s,x,y,r=(Q(u)-v for u,v in zip(bild,lesewerte(f)))
    f.update(zip(FREI,((2*r-s+y)/2,(s-2*r-x)/2,(s+x)/2,(s-y)/2)))
    return [[f[i,j] for j in range(4)] for i in range(4)]
def punktprodukt(a,b):
    f,g=feld(a),feld(b)
    return [[f[i,j]*g[i,j] for j in range(4)] for i in range(4)]
def verbund(A,B):
    """Gemeinsame passende x-Adresse muss vorab in denselben Rahmen gebracht sein."""
    A,B=set(A),set(B)
    C={(x,y,z) for x,y in A for t,z in B if x==t}
    return C,A-{(x,y) for x,y,z in C},B-{(x,z) for x,y,z in C}
def trenne(C,links=(),rechts=()):
    return ({(x,y) for x,y,z in C}|set(links),{(x,z) for x,y,z in C}|set(rechts))
def ausgabe(m,n):
    if type(n)!=int or n<=0 or any(type(v)!=int for row in m for v in row):
        raise ValueError('Ganzzahlige Zähler und positiver ganzzahliger Nenner erforderlich')
    f=feld(m)
    werte,rest=packe(m)
    zurueck=lies(werte,rest)
    assert zurueck==m
    print('Summe, rechts minus links, oben minus unten, Ecken minus Kern')
    print(*(str(v/n) for v in werte))
    print('Eckmaske links oben',*(str(v/n) for v in lesewerte({(0,0):f[0,0]})))
    print('Zwölf Restzähler',*(str(v) for v in rest))
    print('Rückweg 16/16, Nenner',n)
    for row in zurueck:print(*(str(v) for v in row))
if __name__=='__main__':
    if len(sys.argv)>1:
        obj=json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
        ausgabe(obj['zeilen'],obj['nenner'])
    else:
        for alt in (0,1):
            m=[[18,16,18,0] for _ in range(4)]
            m[0][:2]=[18-alt,16+alt]
            m[3][:2]=[18+alt,16-alt]
            ausgabe(m,72)
        a=set(product(range(3),repeat=2))
        for v in [a,{(0,i) for i in range(3)}]:
            c,l,r=verbund(v,a)
            assert trenne(c,l,r)==(v,a)
            print('XY × XZ | passende Tripel',len(c),'| fehlt links',len(l),'| fehlt rechts',len(r))
