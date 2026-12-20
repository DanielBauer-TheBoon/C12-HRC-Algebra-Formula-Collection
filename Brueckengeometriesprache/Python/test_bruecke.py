"""Gegenprobe über die öffentliche Schnittstelle des installierten Pakets."""
from itertools import product
import json
from hrcq import kreuz, pruefe, vergleiche, wuerfel


def form(achsen, *zellen):
    return dict(achsen=achsen, einheit='u', rahmen='O', zellen=list(map(list, zellen)))


def test_bruecke():
    assert vergleiche('6/8', '3/4') is True
    assert vergleiche('6/8', '2/3') is False
    assert wuerfel(16).schale == 16**3 - 14**3 == 1352
    a = form('XY', (0, 0), (0, 1), (0, 2), (30, 30))
    b = form('ZX', (28, 0), (29, 0), (30, 0), (0, 2))
    k = form('X', (0,), (2,))
    v = form('YZX', *product(range(3), range(28, 31), range(3)))
    for l, r in [(a, b), (b, a), (k, a), (a, v), (v, k), (v, v), (a, form('X'))]:
        x, y = l['achsen'], r['achsen']
        achsen = ''.join(dict.fromkeys(x + y))
        # Unabhängige Referenz durch kartesisches Produkt mit Adressvergleich.
        treffer = set()
        for p, q in product(l['zellen'], r['zellen']):
            links, rechts = dict(zip(x, p)), dict(zip(y, q))
            if all(links[i] == rechts[i] for i in set(x) & set(y)):
                treffer.add(tuple((links | rechts).values()))
        e = json.loads(json.dumps(kreuz(l, r), allow_nan=False))
        assert (e['a'], e['b'], e['achsen']) == (x, y, achsen)
        assert e['einheit'] == 'u' and e['rahmen'] == 'O'
        assert sorted(map(tuple, e['zellen'])) == sorted(treffer)
        for f, name in [(l, 'rest_a'), (r, 'rest_b')]:
            gebunden = {tuple(t[achsen.index(i)] for i in f['achsen']) for t in treffer}
            rest = set(map(tuple, f['zellen'])) - gebunden
            assert sorted(map(tuple, e[name])) == sorted(rest)
        assert pruefe(l, r, e) is True
        falsch = e['zellen'][1:] if treffer else [[0] * len(achsen)]
        assert pruefe(l, r, dict(e, zellen=falsch)) is False
    e = kreuz(a, b)
    for feld in ('rest_a', 'rest_b'):
        assert e[feld] and pruefe(a, b, dict(e, **{feld: []})) is False
    for falsch in [dict(k, einheit='v'), dict(k, rahmen='P'), form('Z', (0,)),
                   form('X', (1,)), form('X', (0,), (0,)), form('X', (32,)),
                   form('X', (-2,)), form('XY', (0,)), form('XX', (0, 0))]:
        try:
            kreuz(a, falsch)
        except ValueError:
            continue
        raise AssertionError(f'Unzulässige Eingabe angenommen: {falsch}')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Python ohne -O starten')
    test_bruecke()
    print('PASS_SCOPED | 7 JSON-Rundreisen, 9 gezielte Änderungen, 9 unzulässige Eingaben')
