"""Prüfung der kurzen Rechenbeispiele und der Randregel. Python ab 3.10."""
import sys
from pathlib import Path
from itertools import product
from collections import Counter
import csv
sys.dont_write_bytecode=True
if not __debug__: raise RuntimeError("Python ohne -O starten")
alpha = Path(sys.argv[1] if len(sys.argv)>1 else 'Alpha').resolve()
sys.path.insert(0,str(alpha))
from Zelltest import katalog
from Gegenrechnung import binaer, Q

def teil(w):
    return {''.join(s) for s in product(*[('0','1','*') if c=='*' else (c,) for c in w])}

def dim(z):return z.count('*')

def frei(F,x,ges):
    rand=teil(x)-{x}
    return rand<=F and not any(z!=x and x in teil(z) for z in F)

def schritt(F,x,ges):
    return (F ^ {x}) if frei(F,x,ges) else F

def sequenz(F,G):
    a=sorted(G-F,key=lambda x:(dim(x),x))
    b=sorted(F-G,key=lambda x:(dim(x),x),reverse=True)
    X=F
    for z in a+b:
        Y=schritt(X,z,None)
        assert Y!=X
        X=Y
    assert X==G
    return a,b

for d in (1,2,3):
    body='*'*d
    ring=teil(body)-{body}
    assert [len(ring),len(teil(body))]==[3**d-1,3**d]
    assert schritt(ring,body,None)==teil(body)
    assert schritt(teil(body),body,None)==ring
    for r in ring:
        if dim(r)==d-1:
            assert schritt(ring-{r},body,None)==ring-{r}
            assert schritt(teil(body),r,None)==teil(body)
    print(f'{d}D | {len(ring)} → {len(ring)+1} → {len(ring)} | Randlücken und abhängige Zellen geprüft')
F,G=teil('0**'),teil('*0*')
a,b=sequenz(F,G)
assert (len(F),len(F|G),len(G))==(9,15,9)
assert [dim(z) for z in a]==[0,0,1,1,1,2] and len(a)==len(b)==6
assert len(F&G)==3 and len(F^G)==12
assert (len(teil('1**')&F),len(G&F))==(0,3)
print('Benachbarte Quadrate | 9 → 15 → 9 | 6 Ergänzungen, 6 Rücknahmen | gemeinsame Kante und beide Endpunkte bleiben')
def q(p):return sum(i*i for i in p)
assert (q((1,0,0)),q((1,1,1)))==(1,3)
for x,y,z in [(1,2,2),(-1,2,2)]:
    a,b,c=q((x,y)),q((y,z)),q((x,z))
    assert (a,b,c)==(5,8,5) and (a+b+c)//2==9
    assert ((a+c-b)//2,(a+b-c)//2,(b+c-a)//2)==(1,4,4)
print('Ebenenquadrate | (5,8,5) → (1,4,4) → 9 | beide Vorzeichen von x möglich')
n=0
for row in csv.DictReader((alpha/'Sprachtabelle.tsv').read_text(encoding='utf-8-sig').splitlines(),delimiter='\t'):
    bits=row['Bits'];args=tuple(map(Q,row['Eingabe'].split(','))) if row['Eingabe']!='_' else ()
    for alt in (bits[:-1],bits+'0','0'+bits[1:]):
        try:binaer(alt,args)
        except (ValueError, StopIteration, IndexError, ZeroDivisionError):n+=1
        else:raise AssertionError(row['ID'])
assert n==117
print('Bitstrom | 117 von 117 Manipulationen verworfen')
print('PASS_SCOPED')
