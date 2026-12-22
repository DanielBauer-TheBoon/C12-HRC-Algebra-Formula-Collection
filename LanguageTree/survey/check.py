"""Recount all 24 × 48 pairs from the distributed single-reader table."""
import csv
import sys
from array import array
from collections import Counter
from itertools import combinations, product
from math import factorial
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O so that all checks are active.")
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "examples"))
from Anwendung import hrcq15

N = 1 << 16
READERS = [f"S{i:02}" for i in range(24)]
METHODS = [f"M{i:02}" for i in range(1, 49)]


def table(name):
    with (ROOT / "book" / "Reference" / name).open(encoding="utf-8-sig", newline="") as f:
        return list(csv.DictReader(f, delimiter=";"))


def geometry():
    """Compute each open-block update by counting occupied face neighbours."""
    coords = list(product(range(4), range(2), range(2)))
    neighbours = []
    for p in coords:
        neighbours.append(sum(1 << (15-i) for i, q in enumerate(coords)
                              if sum(abs(a-b) for a, b in zip(p, q)) == 1))
    step = [sum(((x & mask).bit_count() % 2) << (15-i)
                for i, mask in enumerate(neighbours)) for x in range(N)]
    orbit = [list(range(N))]
    for _ in range(6):
        orbit.append([step[x] for x in orbit[-1]])
    assert orbit[6] == orbit[0]
    return orbit[:6]


def shortest():
    """Take the XOR closure first. Enumerate shortest sets independently."""
    terms = hrcq15.WORDS
    assert len(set(terms)) == len(terms) == 185 and 0 not in terms
    closure = {0}
    for t in terms:
        closure.update({x ^ t for x in closure})
    assert len(closure) == 2048
    # A repeated term cancels, so no shortest expression can use one twice.
    counts = {0: (1, 1)}
    by_length = (Counter(terms),
                 Counter(a ^ b for a, b in combinations(terms, 2)),
                 Counter(a ^ b ^ c for a, b, c in combinations(terms, 3)))
    for k, cases in enumerate(by_length, 1):
        for x, n in cases.items():
            counts.setdefault(x, (n, n * factorial(k)))
    assert counts.keys() == closure
    assert sum(a > 1 for a, b in counts.values()) == 1758
    assert sum(b > 1 for a, b in counts.values()) == 1862
    assert sum(a for a, b in counts.values()) == 66098
    assert sum(b for a, b in counts.values()) == 356138
    assert counts[0x033F] == (2, 4)
    print("D4  2,048 words, 1,758 with multiple shortest sets, 1,862 with multiple orders")
    return counts


def partition(values):
    """Equal outputs get the same label, assigned in order of first appearance."""
    rank = {}
    labels = array("H", (rank.setdefault(v, len(rank)) for v in values))
    assert len(labels) == N
    return labels.tobytes(), len(rank)


def readers(orbit):
    labels = {}
    columns = []
    phase0, six = {}, {}
    raw = {}
    ref = table("Leser.csv") + table("Methoden.csv")
    assert [r["ID"] for r in ref] == READERS + METHODS
    source = ROOT / "examples" / "Anwendung" / "Klassen.bin"
    assert array("H").itemsize == 2 and source.stat().st_size == 72 * N * 2
    with source.open("rb") as f:
        for record in ref:
            key = record["ID"]
            v = array("H")
            v.fromfile(f, N)
            if sys.byteorder != "little":
                v.byteswap()
            if key in {"S00", "M09", "S14"}:
                raw[key] = v
            if key == "M48":
                # These class identifiers label the partition by next states.
                # A singleton is represented by its input, not its new mask.
                assert partition(v) == partition(orbit[1]) and list(v) == orbit[0]
            assert len(set(v)) == int(record.get("Reduziert", record.get("Klassen")))
            phase0[key] = v
            p, n = partition((v[a], v[b], v[c], v[d], v[e], v[g])
                             for a, b, c, d, e, g in zip(*orbit))
            if p not in labels:
                labels[p] = len(columns)
                columns.append(array("H", p))
            six[key] = (labels[p], n)
    grouped = {}
    for key, (label, n) in six.items():
        grouped.setdefault(label, []).append(key)
    expected = table("Gleichheit.csv")
    assert len(expected) == len(grouped)
    for row in expected:
        ref_id = row["Vertreter"]
        label, n = six[ref_id]
        assert grouped.pop(label) == row["Kennungen"].split("+")
        assert int(row["Klassen"]) == n and int(row["Einzelbits"]) == (n-1).bit_length()
    print(f"Readers  72 individual columns, {len(columns)} distinct six-phase partitions")
    return phase0, {k: v[0] for k, v in six.items()}, columns, raw


def fixtures(raw, orbit, counts):
    a, b, c = raw["S00"], raw["M09"], raw["S14"]
    assert all(c[x] == sum((0, 1, 1, 3)[(x >> j) & 3] << j for j in range(0, 16, 2))
               for x in range(N))

    def retain(pool, x, phase):
        y = phase[x]
        return [v for v in pool if a[phase[v]] == a[y] and b[phase[v]] == b[y]]

    def prefix(x, third):
        pool = range(N)
        sizes = []
        for phase in orbit:
            pool = retain(pool, x, phase)
            if third:
                pool = [v for v in pool if c[phase[v]] == c[phase[x]]]
            sizes.append(len(pool))
        return pool, sizes

    first, sizes = prefix(0x05A5, False)
    assert first == [0x03A3, 0x03C3, 0x05A5, 0x05C5] and sizes == [32, 4, 4, 4, 4, 4]
    assert not set(first).intersection(counts)
    assert prefix(0x05A5, True) == ([0x05A5], [4, 1, 1, 1, 1, 1])
    second = prefix(0x53C5, False)[0]
    assert second == [0x33A5, 0x35A3, 0x53C5, 0x55C3]
    assert all(counts[x][1] == 12 for x in second)
    assert [x for x in second if c[x] == 0x53C5] == [0x53C5]
    print("Cases  05A5 outside D4, 53C5 within D4, four aligned candidates each")


def stats(keys):
    cnt = Counter(keys)
    peak = max(cnt.values())
    return len(cnt), sum(n == 1 for n in cnt.values()), peak, (peak-1).bit_length()


def measures(a, b, orbit, counts):
    # Because step^6 is the identity, rotating both complete rows by k
    # is the same as observing the word after k updates. Use the smallest
    # *paired* label in each allowed orbit as the class representative.
    pair = list(zip(a, b))
    even = list(map(min, pair, map(pair.__getitem__, orbit[2]), map(pair.__getitem__, orbit[4])))
    free = list(map(min, even, map(even.__getitem__, orbit[1])))
    profiles = Counter(pair[x] for x in counts)
    unique = sum(n == 1 for n in profiles.values())
    exact = sum(n == 1 and profiles[pair[x]] == 1 for x, (_, n) in counts.items())
    return (stats(pair), stats(even), stats(free)), (unique, exact)


def separates(a, b):
    seen = set()
    for pair in zip(a, b):
        if pair in seen:
            return False
        seen.add(pair)
    return True


def survey(orbit, counts, phase0, six, columns):
    with (ROOT / "catalogue" / "pairs.csv").open(encoding="utf-8-sig", newline="") as f:
        rows = list(csv.DictReader(f))
    lookup = {(r["reader"], r["method"]): r for r in rows}
    assert len(lookup) == len(rows) == 1152
    complete = {k for k, v in phase0.items() if len(set(v)) == N}
    cache = {}
    first = aligned = restricted = unique_words = exact_cases = 0
    for s, m in product(READERS, METHODS):
        r = lookup.pop(("TREE1/" + s, "TREE1/" + m))
        first += s in complete or m in complete or separates(phase0[s], phase0[m])
        key = tuple(sorted((six[s], six[m])))
        if key not in cache:
            cache[key] = measures(columns[key[0]], columns[key[1]], orbit, counts)
        values, (n, exact) = cache[key]
        for mode, data in zip(("aligned", "station", "unknown"), values):
            expected = tuple(int(r[mode + "_" + f]) for f in ("classes", "unique", "peak", "bits"))
            assert data == expected, (s, m, mode, data, expected)
        aligned += values[0][0] == N
        restricted += n == len(counts)
        unique_words += n
        exact_cases += exact
    assert not lookup and (first, aligned, restricted) == (436, 735, 750)
    results = exact_cases, unique_words-exact_cases, 1152*len(counts)-unique_words
    assert results == (180750, 1825013, 353533)
    print("Pairs  1,152 × 3 phase regimes, 13,824 numerical cells matched")
    print("Separating pairs  436 first, 735 aligned, 750 aligned within D4")
    print("D4 word and order unique  180,750   Word only  1,825,013   Neither  353,533")
    print("PASS")


if __name__ == "__main__":
    phases = geometry()
    histories = shortest()
    single, groups, data, raw_columns = readers(phases)
    fixtures(raw_columns, phases, histories)
    survey(phases, histories, single, groups, data)
