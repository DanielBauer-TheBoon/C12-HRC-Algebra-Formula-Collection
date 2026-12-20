"""Dynamische Gegenprobe zu HRC-Q Alpha. Python ab 3.10, nur Standardbibliothek und Zelltest.
Aufruf: python3 Wuerfel.py [Pfad/zum/entpackten/Alphaordner]
Modell: Teilkomplexe einer Einheitszelle einschließlich der leeren Belegung.
Ein bewachter Schritt kippt eine Zelle, falls der Randabschluss erhalten bleibt.
Gesperrte Schritte lassen die Belegung unverändert.
"""
from collections import Counter, deque
from itertools import permutations, product
from math import factorial
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Die Gegenprobe braucht aktive assert-Anweisungen.")
sys.dont_write_bytecode = True
alpha = Path(sys.argv[1] if len(sys.argv) > 1 else 'Alpha').resolve()
if not (alpha / 'Zelltest.py').is_file():
    raise SystemExit('Bitte den Ordner mit Zelltest.py als Argument angeben.')
sys.path.insert(0, str(alpha))
from Zelltest import katalog


def rahmen(d, k):
    """Signierte Achsenpermutationen, Wirkung auf Zellwörter, ohne Orientierungsgewichte."""
    idx = {w: i for i, w in enumerate(k.worte)}
    flip = {'0': '1', '1': '0', '*': '*'}
    gruppe = {}
    for p in permutations(range(d)):
        inv = sum(a > b for j, a in enumerate(p) for b in p[j+1:])
        for s in product((0, 1), repeat=d):
            def bild(w):
                return ''.join(flip[w[a]] if b else w[a] for a, b in zip(p, s))
            g = tuple(idx[bild(w)] for w in k.worte)
            assert len(set(g)) == len(g) and g not in gruppe
            # Auch jeder bewachte Schritt wird durch Mitführen der Zelladresse transportiert.
            for x, rand in enumerate(k.raender):
                assert {g[y] for y in rand} == set(k.raender[g[x]])
            gruppe[g] = (-1)**(inv+sum(s))
    assert len(gruppe) == factorial(d)*2**d
    for g, sg in gruppe.items():
        for h, sh in gruppe.items():
            assert gruppe[tuple(g[j] for j in h)] == sg*sh
    return gruppe


def ordnung(g):
    e = tuple(range(len(g)))
    h, n = g, 1
    while h != e:
        h = tuple(g[j] for j in h)
        n += 1
    return n


def klassen(mengen, gruppe):
    vertreter = {}
    for m in sorted(mengen):
        if m not in vertreter:
            bits = [i for i in range(m.bit_length()) if (m >> i) & 1]
            orbit = {sum(1 << g[i] for i in bits) for g in gruppe}
            assert m == min(orbit) and orbit <= mengen
            for n in orbit:
                assert n not in vertreter
                vertreter[n] = m
    return vertreter


def wege(k, basis=0):
    """Suche nur aufbauende Schritte. Die Gegenrichtung wird einzeln überprüft."""
    zustand = {m for m in k.teile if m & basis == basis}
    unten = [sum(1<<j for j in r) for r in k.raender]
    oben = [sum(1<<j for j, r in enumerate(k.raender) if i in r)
            for i in range(len(k.worte))]
    def schritt(m,i):
        if basis & (1<<i) or unten[i] & m != unten[i] or oben[i] & m:
            return m
        return m ^ (1<<i)
    worte = {basis: ()}
    offen = deque([basis])
    erlaubt = 0
    while offen:
        m = offen.popleft()
        for i in range(len(k.worte)):
            n = schritt(m, i)
            assert (m != n) == ((m ^ (1<<i)) in zustand)
            assert schritt(n, i) == m
            erlaubt += n != m
            if n > m and n not in worte:
                worte[n] = worte[m]+(i,)
                offen.append(n)
    assert worte.keys() == zustand
    for m, wort in worte.items():
        assert len(wort) == (m ^ basis).bit_count()
        n = basis
        for i in wort:
            n = schritt(n, i)
        assert n == m
        for i in reversed(wort):
            n = schritt(n, i)
        assert n == basis
    return zustand, erlaubt, max(map(len, worte.values())), schritt


def pruefe(d, voll=False):
    k = katalog(d)
    gruppe = rahmen(d, k)
    positiv = {g for g in gruppe if gruppe[g] == 1}
    basis = sum(1<<i for i,w in enumerate(k.worte) if voll and w.count('*') < 2)
    formen, frei, laenge, schritt = wege(k, basis)
    alle, direkt = klassen(formen, gruppe), klassen(formen, positiv)
    assert all(alle[m] == k.klassen[m][0] for m in formen)
    a, b = len(set(alle.values())), len(set(direkt.values()))
    tag = 'K3 mit zwölf festen Kanten' if voll else f'K{d}'
    assert (len(formen),a) == ((65,11) if voll else {1:(5,4),2:(48,15),3:(15936,523)}[d])
    print(f'{tag} | {len(formen)} Formen | {a} Klassen unter {len(gruppe)} Rahmen | '
          f'{b} unter {len(positiv)} orientierungserhaltenden Rahmen')
    print(f'  {len(formen)} Herleitungen und Rückwege ab Basis | maximal {laenge} Schritte | '
          f'{frei} gerichtete erlaubte Wechsel')
    if not voll:
        for name, gset in [('alle',gruppe),('positiv',positiv)]:
            verteilung = Counter(ordnung(g) for g in gset)
            assert 12 not in verteilung
            print(f'  Ordnungen {name} (Ordnung, Anzahl) {sorted(verteilung.items())}')
    if d == 3:
        # Gleicher Ausgangsorbit, beide Ergänzungen wirklich erlaubt, verschiedene Zielorbits.
        x, y, z = ('0**','1**','*0*') if voll else ('000','100','111')
        i = k.worte.index(x)
        l, r = (basis | (1<<k.worte.index(w)) for w in (y,z))
        l2, r2 = schritt(l,i), schritt(r,i)
        assert l2 > l and r2 > r
        for t in (alle,direkt):
            assert t[l] == t[r] and t[l2] != t[r2]
        print(f'  Gleiche Klasse bei {y} und {z}. Beide um {x} ergänzt, verschiedene Zielklassen.')
        if not voll:
            # Feste Adresse je Rang. Rahmen sind auf den Zellen jedes Rangs transitiv.
            for w in ('000','*00','**0','***'):
                i = k.worte.index(w)
                targets = {}
                for m in formen:
                    targets.setdefault(alle[m],set()).add(alle[schritt(m,i)])
                unscharf = sum(len(s)>1 for s in targets.values())
                print(f'  Adresse {w} | {unscharf} von {a} Ausgangsklassen mit mehreren Zielklassen, Sperre zählt als Stillstand')


if __name__ == '__main__':
    for dim in (1,2,3):
        pruefe(dim)
    pruefe(3,True)
    print('PASS_SCOPED')
