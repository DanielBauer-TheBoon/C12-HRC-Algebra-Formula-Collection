"""Lokale Zellprobe für HRC-Q. Python 3.10+, nur Standardbibliothek.

python3 Zelltest.py prüft die Einheitszelle in W16, ohne Dateien zu schreiben.
schreibe_katalog(pfad) erzeugt die beiden Eingabetabellen für kontakt.py.
Der lokale Bitindex ist nur ein Tabellenindex. Für Raumadressen, Rand, Codes
und Schichtschnitte gilt durchgehend die Implementierung aus raumsyntax.py.
"""
import csv
from collections import Counter
from dataclasses import dataclass
from functools import cache
from itertools import permutations, product
from math import factorial
from pathlib import Path

from raumsyntax import Complex, address, boundary


@dataclass
class Katalog:
    worte: tuple[str, ...]
    adressen: tuple[int, ...]
    raender: tuple[dict[int, int], ...]      # lokaler Randindex -> Vorzeichen
    teile: dict[int, tuple[int, ...]]       # Maske -> unten, Mitte, oben
    klassen: dict[int, tuple[int, int, int]]  # Vertreter, Orbitgröße, Stabilisator

    def anzahl(self, maske):
        zahlen = [0] * 4
        for i, wort in enumerate(self.worte):
            if maske & (1 << i):
                zahlen[wort.count("*")] += 1
        return tuple(zahlen)


def ternaer(wort):
    """Die erste Achse zählt am schnellsten, * ist die dritte Ziffer."""
    return sum("01*".index(c) * 3**i for i, c in enumerate(wort))


def schichten(d, index):
    """Eigene endliche Erzeugung durch Schnitt senkrecht zur letzten Achse.

    Beide Enden sind frei wählbare Teilkomplexe. Genau die Teilkomplexe
    ihres Schnitts sind als Zwischenlage zulässig. Die drei Lagen besetzen
    disjunkte Zellbits, daher ist die Zerlegung eindeutig.
    """
    if d == 0:
        return {0: (), 1: ()}  # leere Menge oder Punkt
    basis = katalog(d-1)
    lagen = {}
    for zeichen in "0*1":
        bits = [1 << index[w + zeichen] for w in basis.worte]
        lagen[zeichen] = {
            m: sum(b for j, b in enumerate(bits) if m & (1 << j))
            for m in basis.teile
        }
    teile = {}
    for a, b in product(basis.teile, repeat=2):
        for c in basis.teile:
            if c & a & b == c:
                maske = lagen["0"][a] | lagen["*"][c] | lagen["1"][b]
                assert maske not in teile
                teile[maske] = (a, c, b)
    return dict(sorted(teile.items()))


def rahmenklassen(d, index, teile):
    """Alle Achsenvertauschungen und unabhängigen Umkehrungen, auch Spiegelungen."""
    spiegel = str.maketrans("01", "10")
    rahmen = set()
    for achsen in permutations(range(d)):
        for umkehr in product((False, True), repeat=d):
            def bild(w):
                return "".join(w[i].translate(spiegel) if r else w[i]
                               for i, r in zip(achsen, umkehr))
            rahmen.add(tuple(1 << index[bild(w)] for w in index))
    assert len(rahmen) == 2**d * factorial(d)
    klassen = {}
    for m in teile:  # aufsteigend, also zuerst der kleinste Vertreter
        if m in klassen:
            continue
        belegt = [i for i in range(len(index)) if m & (1 << i)]
        orbit = Counter(sum(r[i] for i in belegt) for r in rahmen)
        assert len(orbit) * orbit[m] == len(rahmen)
        for n, vielfachheit in orbit.items():
            assert n in teile and n not in klassen and vielfachheit == orbit[m]
            klassen[n] = (m, len(orbit), orbit[m])
    return klassen


@cache
def katalog(d):
    if d not in range(4):
        raise ValueError("Nur Trägerdimensionen von 0 bis 3")
    worte = tuple(sorted(("".join(t) for t in product("01*", repeat=d)),
                         key=lambda w: (w.count("*"), ternaer(w))))
    index = {w: i for i, w in enumerate(worte)}
    adressen = tuple(address(tuple("0*1".index(c) for c in w)) for w in worte)
    lokal = {j: i for i, j in enumerate(adressen)}
    raender = []
    for w, j in zip(worte, adressen):
        rand = boundary(d, {j: 1})
        assert len(rand) == 2 * w.count("*") and not boundary(d, rand)
        # Direkte Vorzeichenkontrolle in der Reihenfolge der freien Achsen.
        vorzeichen = 1
        for achse, c in enumerate(w):
            if c == "*":
                assert rand[j-31**achse] == -vorzeichen
                assert rand[j+31**achse] == vorzeichen
                vorzeichen *= -1
        raender.append({lokal[k]: s for k, s in rand.items()})
    teile = schichten(d, index)
    return Katalog(worte, adressen, tuple(raender), teile,
                   rahmenklassen(d, index, teile))


def schreibe_katalog(pfad):
    """Zwei aus den Regeln erzeugte CSV-Dateien im angegebenen Verzeichnis."""
    ziel = Path(pfad)
    ziel.mkdir(parents=True, exist_ok=True)
    with (ziel / "Zellen.csv").open("w", encoding="utf-8", newline="") as z, \
         (ziel / "Teilkomplexe.csv").open("w", encoding="utf-8", newline="") as t:
        zellen, teile = [csv.writer(f, delimiter=";", lineterminator="\n") for f in (z, t)]
        zellen.writerow(("d", "Bit", "Bitwert", "Wort", "Ternärcode", "Dimension",
                         "Randmaske", "Rand_als_Vorzeichen_mal_Bitindex"))
        teile.writerow(("d", "Index", "Maske", "Vertreter", "Orbitgroesse", "Stabilisator",
                        "Dimension", "Ecken", "Kanten", "Flaechen", "Volumenzellen"))
        for d in (1, 2, 3):
            k = katalog(d)
            for i, w in enumerate(k.worte):
                rand = k.raender[i]
                zellen.writerow((d, i, 1 << i, w, ternaer(w), w.count("*"),
                                 sum(1 << j for j in rand),
                                 ",".join(f"{s:+d}*{j}" for j, s in rand.items())))
            for i, m in enumerate(k.teile):
                zahlen = k.anzahl(m)
                dim = max((j for j, n in enumerate(zahlen) if n), default=-1)
                teile.writerow((d, i, m, *k.klassen[m], dim, *zahlen))


def wechselprobe(k):
    """Jedes Einzelbit wie in Lokal.lean gegen die vollständige Liste prüfen."""
    unten = [sum(1 << j for j in rand) for rand in k.raender]
    oben = [sum(1 << j for j, rand in enumerate(k.raender) if i in rand)
            for i in range(len(k.worte))]

    def schritt(m, i):
        frei = m & unten[i] == unten[i] and not m & oben[i]
        return m ^ (1 << i) if frei else m

    erlaubt = 0
    for m in k.teile:
        for i in range(len(k.worte)):
            n = schritt(m, i)
            assert (n != m) == ((m ^ (1 << i)) in k.teile)
            assert schritt(n, i) == m
            erlaubt += n != m
    return erlaubt, len(k.teile) * len(k.worte)


def rueckprobe(d, unten):
    """Jede Schicht durch ihren bereits geprüften Rückweg aus kleineren Zellen ersetzen."""
    k = katalog(d)
    globalbits = [1 << j for j in k.adressen]
    ausgabe = {}
    for m, tripel in k.teile.items():
        bits = sum(b for i, b in enumerate(globalbits) if m & (1 << i))
        original = Complex(d, bits)
        code = original.code()
        assert code.startswith(f"K{d}:") and len(code) == 3 + (31**d + 3)//4
        gelesen = Complex.parse(code)
        assert gelesen == original and gelesen.counts == k.anzahl(m)[:d+1]
        for grad in range(d+1):
            assert not boundary(d, boundary(d, gelesen.chain(grad)))
        # Erste drei Lagen der Einheitszelle, dazu alle 28 leeren W16-Lagen.
        erwartet = tuple(unten[n] for n in tripel) + (unten[0],) * 28
        lagen = gelesen.slices(d-1)
        assert lagen == erwartet
        aufgebaut = Complex.stack(d-1, erwartet)
        assert aufgebaut == gelesen
        ausgabe[m] = aufgebaut
    return ausgabe


def verwerfen(funktion, *argumente):
    try:
        funktion(*argumente)
    except ValueError:
        return
    raise AssertionError(f"{funktion.__name__} nahm eine ungültige Eingabe an")


def gegenproben(d):
    # Lösche jedes unmittelbare Randbit einzeln in der abgeschlossenen Zelle.
    k = katalog(d)
    fehler = 0
    for w, rand in zip(k.worte, k.raender):
        ort = tuple("0*1".index(c) for c in w)
        zelle = Complex.from_cells(d, [ort])
        for j in rand:
            ohne = zelle.bits & ~(1 << k.adressen[j])
            verwerfen(Complex, d, ohne)
            fehler += 1
    leer = Complex(d-1)
    lagen = [leer] * 31
    lagen[29] = Complex.full(d-1)  # Intervall ohne Enden am oberen Gitterrand
    verwerfen(Complex.stack, d-1, lagen)
    verwerfen(Complex.stack, d-1, lagen[:-1])
    verwerfen(Complex.parse, Complex(d).code()[:-1])
    # Ergänzende Achsenprobe über W16 mit belegten Zwischenlagen bis Schicht 30.
    bruecke = Complex.from_cells(d, [(t,) * d for t in range(1, 31, 2)])
    for achse in range(d):
        lagen = bruecke.slices(achse)
        assert len(lagen) == 31 and all(s.bits for s in lagen)
        assert Complex.stack(achse, lagen) == bruecke
    return fehler


def main():
    if not __debug__:
        raise RuntimeError("Python ohne -O starten")
    unten = {0: Complex(0), 1: Complex(0, 1)}
    for d, soll, orbits in ((1, 5, 4), (2, 48, 15), (3, 15936, 523)):
        k = katalog(d)
        assert len(k.teile) == soll and len(set(k.klassen.values())) == orbits
        unten = rueckprobe(d, unten)
        frei, alle = wechselprobe(k)
        fehlend = gegenproben(d)
        print(f"K{d} | {soll} Festcodes mit Rückweg | {orbits} Rahmenklassen | "
              f"{frei}/{alle} Einzelwechsel frei | {fehlend} fehlende Ränder verworfen")
    vollkantig = [m for m in k.teile if k.anzahl(m)[:2] == (8, 12)]
    assert len(vollkantig) == 65 and len({k.klassen[m] for m in vollkantig}) == 11
    assert Counter(k.anzahl(m)[3] for m in vollkantig) == {0: 64, 1: 1}
    print("Alle zwölf Kanten | 65 Varianten | 11 Rahmenklassen | 64 ohne Volumen, 1 mit Volumen")
    print("PASS_SCOPED | lokale Einheitszellen | jeweils 31 Schichten | orientierter Rand² = 0")


if __name__ == "__main__":
    main()
