"""Reicht eine mitgeführte Adresse für den dynamischen Rückweg im Quotienten?
Aufruf: python3 Markierung.py [Alphaordner]. Neben Wuerfel.py aufbewahren.
"""
import sys
sys.dont_write_bytecode = True
from Wuerfel import katalog, rahmen, klassen, wege


def test(d, positiv=False, fest=False):
    k = katalog(d)
    gruppe = [g for g,v in rahmen(d, k).items() if not positiv or v == 1]
    basis = sum(1<<i for i,w in enumerate(k.worte) if fest and w.count('*') < 2)
    formen, _, _, schritt = wege(k,basis)
    adressen = [i for i in range(len(k.worte)) if not (1<<i) & basis]
    kanon = klassen(formen,gruppe)
    # Jedes Paar aus Form und markierter Adresse erhält eine gemeinsame Normalform.
    # Beim Wechsel bleibt die Markierung auch nach Entfernen der Zelle bestehen.
    norm = {}
    for rep in sorted(set(kanon.values())):
        bits = [i for i in range(len(k.worte)) if (rep >> i) & 1]
        bilder = [sum(1<<g[i] for i in bits) for g in gruppe]
        for x in adressen:
            if (rep,x) in norm:
                continue
            for n,g in zip(bilder,gruppe):
                assert kanon[n] == rep
                assert norm.setdefault((n,g[x]),(rep,x)) == (rep,x)
    assert len(norm) == len(formen) * len(adressen)
    ziel = {}
    for (m,x),a in norm.items():
        b = norm[schritt(m,x),x]
        assert ziel.setdefault(a,b) == b
    assert all(ziel[b] == a for a,b in ziel.items())
    fix = sum(a == b for a,b in ziel.items())
    print(f'K{d} | {len(gruppe)} Rahmen | {len(formen)} Formen × {len(adressen)} Adressen = {len(norm)} Paare | '
          f'{len(ziel)} markierte Klassen | {fix} gesperrt | {len(ziel)-fix} beweglich | '
          '0 mehrdeutige Ziele oder Rückwege')


if __name__ == '__main__':
    for dim in (1,2,3):
        test(dim)
    test(3,positiv=True)
    test(3,fest=True)
    print('PASS_SCOPED')
