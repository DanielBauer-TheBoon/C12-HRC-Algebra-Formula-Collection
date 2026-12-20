"""Unabhängige Auszählung und Vergleich der V2-Programme. Python ab 3.10."""
from itertools import product
from pathlib import Path
from fractions import Fraction as Q
import csv,io,zipfile
from formsprache import *
if not __debug__:raise SystemExit('Python ohne -O starten')
def test(t,e,w):
    bits=wort(t)
    assert lies(bits)==uebersetze(t)
    assert lauf(t,e)==lauf(bits,e)==w,(t,e,w)
def sperre(f,*args):
    try:f(*args)
    except ValueError:return
    raise AssertionError((f,args))
def pruefe():
    total=0
    for n in range(33):
        punkt=[0]*4
        flaechen=0
        j=0
        for z,y,x in product(range(n),repeat=3):
            p=x,y,z
            assert linear(n,p)==j and raum(n,j)==p
            j+=1
            r=sum(int(u==0)+int(u==n-1) for u in p)
            flaechen+=r
            if n>1:punkt[r]+=1
        g=lauf(wort('wuerfel(E)'),n)
        assert j==g.gesamt and flaechen==g.aussen
        assert (g.kern,g.flaechenmitten,g.kanten,g.ecken)==tuple(punkt)
        assert g.sonderfall==int(n==1) and sum(punkt)+g.sonderfall==j
        assert g.schale==j-punkt[0]
        for op,wert in [('anzahl',j),('schale',j-punkt[0]),('aussen',flaechen),('kern',punkt[0])]:
            test(op+'(wuerfel(E))',n,wert)
        sperre(raum,n,j)
        total+=j
    print('Seitenzahlen 0 bis 32 |',total,'Zellen, Adressen und exponierte Flächen direkt ausgezählt | 0 Abweichungen')
    for j in range(4096):
        p=(j%16,(j//16)%16,j//256)
        test('raum(16,E)',j,p)
        test('linear(16,E)',p,j)
    test('linear(16,punkt(9,8,7))',None,1929)
    test('raum(16,1929)',None,(9,8,7))
    print('16³ | 4096 Adressen über Text und Bytes in beiden Richtungen geprüft')
    for s in ('wuerfel(-1)','wuerfel(teilen(3,2))','raum(0,0)','raum(16,4096)','linear(16,punkt(16,0,0))','teilen(1,0)'):
        sperre(lauf,s,None)
    a=Form.aus('X',(1,))
    b=Form.aus('Y',(1,))
    test('trennen(produkt(A,B))',(a,b),(a,b))
    test('form(produkt(A,B))',(a,b),Form.aus('XY',(1,1)))
    test('wechsel(wechsel(A,B),B)',(a,(1,)),a)
    test('wechsel(A,B)',(a,(0,)),a)
    sperre(lauf,'binden(A,B)',(a,b))
    sperre(lauf,'produkt(A,A)',(a,b))
    for k in range(17):
        x=Q(k,4)
        for h in range(17):
            y=Q(h,4)
            test('minus(A,mal(teilen(3,4),B))',(x,y),x-Q(3,4)*y)
            test('teilen(mal(minus(A,B),4),3)',(x,x-Q(3,4)*y),y)
    print('Gerichteter Rand | 289 Gewichtspaare und Rückwege | Produkt und Randwechsel korrekt')
    with zipfile.ZipFile(Path(__file__).parent/'Pruefung'/'Grundalgebra.zip') as archive:
        file,=[f for f in archive.namelist() if f.endswith('/Sprachtabelle.tsv')]
        tab=list(csv.DictReader(io.StringIO(archive.read(file).decode('utf-8-sig')),delimiter='\t'))
        assert len(tab)==39
        for zeile in tab:
            s=zeile['Eingabe']
            v=() if s=='_' else tuple(map(Q,s.split(',')))
            test(zeile['Formsprache'],v[0] if len(v)==1 else v,Q(zeile['Soll']))
    print('Grundalgebra | 39/39 der Rechenwege in Text und V2-Bytes | 16 Buchbeispiele')
if __name__=='__main__':pruefe()
