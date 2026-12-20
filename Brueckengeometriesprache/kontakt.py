"""Geordnete Würfelpaare [0,1] und [1,2] in x, jeweils [0,1] in y und z."""
import csv
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
from raumsyntax import Complex, address, boundary


NAHT = address((2, 1, 1))  # W16 verwendet Doppelkoordinaten.
VOLUMEN = tuple(address((x, 1, 1)) for x in (1, 3))


def zeilen(datei):
    with Path(__file__).with_name(datei).open(encoding="utf-8-sig", newline="") as f:
        return [r for r in csv.DictReader(f, delimiter=";") if r["d"] == "3"]


def adressen(versatz):
    zellen = zeilen("Zellen.csv")
    ort = {"0": 0, "*": 1, "1": 2}
    ids = {}
    for r in zellen:
        x, y, z = map(ort.get, r["Wort"])
        ids[int(r["Bit"])] = address((x + versatz, y, z))
    assert len(set(ids.values())) == 27
    for r in zellen:
        rand = {}
        for term in r["Rand_als_Vorzeichen_mal_Bitindex"].split(","):
            if term:
                c, i = map(int, term.split("*"))
                rand[ids[i]] = c
        assert boundary(3, {ids[int(r["Bit"])]: 1}) == rand
    return {1 << i: 1 << j for i, j in ids.items()}


def herkunft(u):
    """Seitenbits 1 = links, 2 = rechts, 3 = beide. Volumen erzwingt die Fläche."""
    if not u.bits & (1 << NAHT):
        return (0,)
    pflicht = sum(1 << i for i, j in enumerate(VOLUMEN) if u.bits & (1 << j))
    return tuple(s for s in (1, 2, 3) if s & pflicht == pflicht)


def ruecklesen(code, zusatz, tabellen):
    u = Complex.parse(code)
    erlaubt = herkunft(u)
    if len(erlaubt) == 1:
        if zusatz is not None:
            raise ValueError("Überflüssige Herkunftsangabe")
        zusatz = erlaubt[0]
    if zusatz not in erlaubt:
        raise ValueError("Fehlende oder widersprüchliche Herkunftsangabe")
    paar = []
    for seite, tabelle in zip((1, 2), tabellen):
        bits = u.bits if seite & zusatz else u.bits & ~(1 << NAHT)
        paar.append(sum(lokal for lokal, globalbit in tabelle.items() if bits & globalbit))
    return tuple(paar)


def main():
    if not __debug__:
        raise RuntimeError("Python ohne -O starten")
    masken = [int(r["Maske"]) for r in zeilen("Teilkomplexe.csv")
              if r["Ecken"] == "8" and r["Kanten"] == "12"]
    assert len(masken) == len(set(masken)) == 65
    tabellen = adressen(0), adressen(2)
    links, rechts = [{m: Complex(3, sum(b for a, b in t.items() if m & a))
                       for m in masken} for t in tabellen]
    gruppen = defaultdict(set)
    for a, b in product(masken, repeat=2):
        l, r = links[a], rechts[b]
        u = l | r
        code = u.code()
        assert code.startswith("K3:") and Complex.parse(code) == u
        seiten = int(NAHT in l.chain(2)) + 2 * int(NAHT in r.chain(2))
        assert (l & r).counts == (4, 4, int(seiten == 3), 0)
        assert u.counts == (12, 20, l.counts[2] + r.counts[2] - (seiten == 3),
                            l.counts[3] + r.counts[3])
        rand = boundary(3, u.chain(3))
        assert rand.get(NAHT, 0) == l.counts[3] - r.counts[3]
        assert not boundary(3, rand)
        erlaubt = herkunft(u)
        zusatz = None if len(erlaubt) == 1 else seiten
        assert ruecklesen(code, zusatz, tabellen) == (a, b)
        assert seiten not in gruppen[u]
        gruppen[u].add(seiten)
    assert all(s == set(herkunft(u)) for u, s in gruppen.items())
    anzahl = Counter(map(len, gruppen.values()))
    assert anzahl == {1: 1025, 2: 64, 3: 1024}
    print(f"{len(gruppen)} K3-Vereinigungen aus {len(masken)**2} geordneten Paaren")
    for n in sorted(anzahl):
        print(f"{anzahl[n]} Vereinigungen | mögliche Rückwege je Vereinigung "
              f"ohne Herkunftsangabe {n} | {n * anzahl[n]} Paare")
    print("Naht im Volumenrand: links +1, rechts −1, beide oder keines 0")
    print(f"PASS_SCOPED | {sum(map(len, gruppen.values()))} eindeutige Rücklesungen "
          f"| {anzahl[1]} ohne Zusatz | {2*anzahl[2]} mit zwei und {3*anzahl[3]} "
          "mit drei möglichen Herkunftswerten")


if __name__ == "__main__":
    main()
