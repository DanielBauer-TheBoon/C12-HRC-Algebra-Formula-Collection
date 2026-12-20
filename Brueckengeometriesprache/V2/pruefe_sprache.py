"""Gegenrechnung für die Formsprache. Aufruf: python3 pruefe_sprache.py

Das Prüfmodell baut die 48 Teilformen einer XY-Zelle aus 512 Bitmasken auf.
Es verwendet die öffentliche Schnittstelle, keine internen Parser- oder
Verbundfunktionen. Alle Vergleiche sind ganzzahlig und deterministisch.
"""
from collections import Counter
from itertools import permutations, product
import sys
sys.dont_write_bytecode = True
if not __debug__:
    raise SystemExit('Bitte Python ohne -O starten.')
from formsprache import Form, lauf, uebersetze, wort, lies, beispiel

BIND = 'binden(A,B)'
TRENN = 'trennen(binden(A,B))'
NIEDRIG = '<1 <2 & BIND > TRENN >'
ZWEITE = 'zweite(A,zaehlen(A,B))'
VEREINIGEN = 'vereinigen(A,B)'
SCHNITT = 'schnitt(A,B)'


def verworfen(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise AssertionError(f'Unzulässige Eingabe angenommen bei {f.__name__}: {args!r}')


def abschluss(zellen):
    """Alle Teilzellen auf einmal durch unabhängige Wahl der Enden ergänzen."""
    return frozenset(q for p in zellen for q in product(
        *((x-1, x, x+1) if x % 2 else (x,) for x in p)))


def quadrate():
    punkte = tuple(product(range(3), repeat=2))
    gueltig = []
    for m in range(1 << len(punkte)):
        zellen = frozenset(p for j,p in enumerate(punkte) if m & (1 << j))
        if zellen == abschluss(zellen):
            gueltig.append(zellen)
        else:
            verworfen(Form, 'XY', zellen)
    assert len(gueltig) == 48
    return gueltig


def gleich(form, achsen, zellen):
    assert isinstance(form, Form)
    assert form.achsen == achsen and form.zellen == zellen, (form, achsen, zellen)


def projektion(zellen, quelle, ziel):
    idx = tuple(quelle.index(a) for a in ziel)
    return frozenset(tuple(p[i] for i in idx) for p in zellen)


def pruefe_bindung(a, b):
    # Referenz durch kartesisches Produkt und Gleichheit der gemeinsamen Spalten.
    x,y = a.achsen,b.achsen
    ziel = x + ''.join(k for k in y if k not in x)
    gemeinsame = [(i,y.index(k)) for i,k in enumerate(x) if k in y]
    neu = [j for j,k in enumerate(y) if k not in x]
    expected = frozenset(p + tuple(q[j] for j in neu)
                         for p,q in product(a.zellen, b.zellen)
                         if all(p[i] == q[j] for i,j in gemeinsame))
    assert abschluss(expected) == expected
    l = projektion(expected,ziel,x)
    r = projektion(expected,ziel,y)
    v = lauf(BIND,(a,b))
    gleich(v.form,ziel,expected)
    assert isinstance(v.links, frozenset) and v.links == a.zellen - l
    assert isinstance(v.rechts, frozenset) and v.rechts == b.zellen - r
    for eingabe in (TRENN,NIEDRIG):
        paar = lauf(eingabe,(a,b))
        assert isinstance(paar,tuple) and len(paar) == 2
        gleich(paar[0],x,a.zellen)
        gleich(paar[1],y,b.zellen)
    return l == a.zellen, r == b.zellen


def quadratpaare(zellen):
    xy = [Form('XY',f) for f in zellen]
    xz = [Form('XZ',f) for f in zellen]
    faelle = Counter()
    for a,b in product(xy,xz):
        l,r = pruefe_bindung(a,b)
        sa = {p[0] for p in a.zellen}
        sb = {p[0] for p in b.zellen}
        assert (l,r) == (sa <= sb,sb <= sa)
        faelle[l,r] += 1
    assert faelle == {(True,True):818,(False,True):727,(True,False):727,(False,False):32}
    assert faelle[True,True]+faelle[True,False] == 1545
    assert faelle[True,True]+faelle[False,True] == 1545
    print('XY + XZ | 2304 Paare | ohne Reste beide 818, nur links 727, nur rechts 727, '
          'keine Seite 32 | je Seite 1545 | mit Resten 2304 vollständige Rückwege')
    for a,b in product(xy,repeat=2):
        l,r = pruefe_bindung(a,b)
        assert (l,r) == (a.zellen <= b.zellen,b.zellen <= a.zellen)
        gleich(lauf(VEREINIGEN,(a,b)),'XY',a.zellen | b.zellen)
        gleich(lauf(SCHNITT,(a,b)),'XY',a.zellen & b.zellen)
        gleich(lauf(ZWEITE,(a,b)),'XY',b.zellen)
    print('XY + XY | 2304 Paare | Bindung, Trennung, Vereinigung, Schnitt und '
          'Rückgewinnung der zweiten Form aus erster Form und Zählung korrekt')


def weitere_achsen():
    # Verschiedene Achsen haben verschiedene Lagen. Eine falsche Positionsbindung
    # bleibt so bei vollständiger Überdeckung nicht unbemerkt.
    mitte = {'X':1,'Y':15,'Z':29}
    namen = [''.join(p) for d in (1,2,3) for p in permutations('XYZ',d)]
    voll = {s: abschluss([tuple(mitte[c] for c in s)]) for s in namen}
    probe = 0
    for x,y in product(namen,repeat=2):
        if not set(x).intersection(y):
            continue
        for a,b in product((voll[x],frozenset()),(voll[y],frozenset())):
            pruefe_bindung(Form(x,a),Form(y,b))
            probe += 1
    # Der einseitige Rest kann selbst unvollständige Randbelegungen enthalten.
    a = Form('X',frozenset({(0,),(1,),(2,)}))
    b = Form('X',frozenset({(0,),(2,)}))
    assert lauf(BIND,(a,b)).links == frozenset({(1,)})
    assert pruefe_bindung(a,b) == (False,True)
    # Der volle zweiseitige Träger bleibt auch am oberen und unteren Gitterrand legal.
    for s in namen:
        f = Form(s,frozenset({(0,)*len(s),(30,)*len(s)}))
        assert pruefe_bindung(f,f) == (True,True)
    print(f'Achsen 1D bis 3D | {probe} Paare mit gemeinsamer Achse, '
          f'{len(namen)} Achsenfolgen an den Grenzen, ein reiner Kantenrest')


def schrift_und_fehler():
    assert uebersetze(TRENN) == NIEDRIG
    assert uebersetze('binden(A, B)') == uebersetze(BIND)
    codes = set()
    abbrueche = 0
    for s in (BIND,TRENN,ZWEITE,VEREINIGEN,SCHNITT):
        bits = wort(s)
        assert isinstance(bits,bytes) and bits and bits not in codes
        codes.add(bits)
        assert lies(bits) == uebersetze(s)
        for i in range(len(bits)):
            verworfen(lies,bits[:i])
            abbrueche += 1
        verworfen(lies,bits+b'\x00')
        verworfen(lies,bits+bits)
    a = Form('XY',frozenset({(0,0)}))
    b = Form('XZ',frozenset({(0,0)}))
    for ausdruck in (ZWEITE,VEREINIGEN,SCHNITT):
        verworfen(lauf,ausdruck,(a,b))
    for ausdruck in ('binden(A,)', 'binden(A,B', 'unbekannt(A,B)', 'trennen(A)',
                      '<1 <2 & BIND > TRENN > >'):
        verworfen(lauf,ausdruck,(a,b))
    for achsen in ('','XX','XYX','XYZX','XW'):
        verworfen(Form,achsen,frozenset())
    for z in [(-2,),(32,),(0,0),(),(1,)]:
        verworfen(Form,'X',frozenset({z}))
    print(f'Schrift | 5 verschiedene Programme | {abbrueche} gekürzte und 10 verlängerte '
          'Bytefolgen verworfen | fehlerhafte Achsen, Eingabetypen und Ausdrücke gesperrt')


if __name__ == '__main__':
    katalog = quadrate()
    print('Quadrat | 512 Belegungen | 48 gültig | 464 Randfehler verworfen')
    quadratpaare(katalog)
    weitere_achsen()
    schrift_und_fehler()
    print('PASS_SCOPED')
