"""A two-bit selector for S00 + M09. Requires Python 3.10+ and no packages.

Bits are numbered from the least significant bit, starting at zero.
compact() needs aligned rows. For unknown orientation, retain the two
complete rows until the shared rotation has been undone.
"""
from collections import Counter
import json

N = 1 << 16
DIGIT = (0, 1, 2, 3, 2, 3, 6, 7, 2, 9, 3, 11, 3, 13, 14, 15)
FIELDS = ("S00_0", "S00_1", "S00_low_2", "S00_low_3",
          "M09_low_0", "M09_low_1", "M09_low_2", "M09_low_3")
OFFSETS = {"aligned": (0,), "station": (0, 2, 4), "free": tuple(range(6))}
WIDTH = {"aligned": 2, "station": 4, "free": 5}


def nibble(w, i):
    return w >> (4 * i) & 15


def s00(w):
    return sum(DIGIT[nibble(w, i)] << (4 * i) for i in range(4))


def m09(w):
    x = ((w << 4) | (w << 8) | (w << 12)) & 65535
    y = ((w | x) & 0x3333) << 2
    z = ((w | x | y) & 0x5555) << 1
    return w & ~(x | y | z)


def step(w):
    return ((w >> 4) ^ ((w & 4095) << 4)
            ^ ((w & 0xCCCC) >> 2) ^ ((w & 0x3333) << 2)
            ^ ((w & 0xAAAA) >> 1) ^ ((w & 0x5555) << 1))


def profile(w):
    if type(w) is not int or not 0 <= w < N:
        raise ValueError("A word must fit in 16 bits")
    s, m = [], []
    for _ in range(6):
        s.append(s00(w))
        m.append(m09(w))
        w = step(w)
    return tuple(s), tuple(m)


def compact(rows):
    s, m = rows
    return s[0], s[1], s[2] & 15, s[3] & 15, *(v & 15 for v in m[:4])


def tag(w):
    def pick(j):
        a = (w >> j) & 1
        b = (w >> (j + 1)) & 1
        return a if a != b else (w >> (j + 8)) & 1
    return pick(1) + 2 * pick(5)


def canonical(x):
    # The canonical representative of {x, x XOR 6} has bit 1 clear.
    return x ^ (6 * ((x >> 1) & 1))


def within(x):
    # Contribution of the two axes inside one slice.
    return ((x & 12) >> 2) ^ ((x & 3) << 2) ^ ((x & 10) >> 1) ^ ((x & 5) << 1)


def bits_from_slices():
    low, fixed = {}, {}
    for x in range(16):
        c = canonical(x)
        assert low.setdefault((DIGIT[x], m09(x)), c) == c
        assert within(x) == within(c)
        if not (c & 4):
            bit = (x >> 1) & 1
            assert fixed.setdefault((c, DIGIT[x]), bit) == bit
    return low, fixed


LOW, FIXED = bits_from_slices()


def invert(fields, marker):
    """Recover a word from eight aligned fields and its two-bit selector.

    Only tiny slice tables are used. Invalid packets raise ValueError.
    A wrong selector can still be valid for a different word.
    """
    if type(marker) is not int or not 0 <= marker < 4:
        raise ValueError("Invalid selector")
    if len(fields) != 8 or any(type(v) is not int or not 0 <= v < (N if i < 2 else 16)
                               for i, v in enumerate(fields)):
        raise ValueError("Invalid fields")
    try:
        # L[i][t] represents the nibble at slice i and step t, modulo XOR 6.
        # Each iteration recovers a new slice from the previous two.
        L = [[LOW[fields[t] & 15, fields[t + 4]] for t in range(4)]]
        for i in range(3):
            L.append([L[i][t + 1] ^ canonical(within(L[i][t]))
                      ^ (L[i - 1][t] if i else 0) for t in range(3 - i)])
        c = [row[0] for row in L]
        b = [0] * 4
        for i in (0, 1):
            # Bit 2 of c indicates unequal middle bits in the original slice.
            a, z = c[i] & 4, c[i + 2] & 4
            selected = (marker >> i) & 1
            b[i] = selected if a else FIXED[c[i], nibble(fields[0], i)]
            if not z:
                b[i + 2] = FIXED[c[i + 2], nibble(fields[0], i + 2)]
            elif not a:
                b[i + 2] = selected
            else:
                # The intervening slice at step one has equal middle bits.
                next_bit = FIXED[L[i + 1][1], nibble(fields[1], i + 1)]
                b[i + 2] = next_bit ^ b[i] ^ ((within(c[i + 1]) >> 1) & 1)
    except KeyError:
        raise ValueError("Incompatible slice data") from None
    w = sum((c[i] ^ (6 * b[i])) << (4 * i) for i in range(4))
    if tag(w) != marker or compact(profile(w)) != tuple(fields):
        raise ValueError("Incompatible compact packet")
    return w


def low_candidates():
    # Optional erasure of S00_low_2. At t=1 the two lowest slices x,y
    # imply the next low slice within(x) XOR y.
    options = {}
    for x in range(16):
        for y in range(16):
            z = within(x) ^ y
            key = DIGIT[x], DIGIT[y], m09(x), m09(z)
            options.setdefault(key, set()).add(DIGIT[z])
    return {key: tuple(sorted(v)) for key, v in options.items()}


OPTIONS = low_candidates()


def invert_seven(fields, marker):
    """Optional finite refinement omitting S00_low_2 only."""
    if len(fields) != 7 or any(type(v) is not int or not 0 <= v < (N if i < 2 else 16)
                               for i, v in enumerate(fields)):
        raise ValueError("Invalid reduced fields")
    key = nibble(fields[1], 0), nibble(fields[1], 1), fields[4], fields[5]
    answers = []
    for missing in OPTIONS.get(key, ()):
        try:
            answers.append(invert((*fields[:2], missing, *fields[2:]), marker))
        except ValueError:
            pass
    if len(answers) != 1:
        raise ValueError("Absent or ambiguous seven-field packet")
    return answers[0]


def rotate(rows, k):
    k %= 6
    return tuple(tuple(row[k:]) + tuple(row[:k]) for row in rows)


def send(w, mode="aligned", shift=0):
    """Mode station uses offsets normalized to even parity at a known start."""
    shifts = OFFSETS[mode]
    if shift not in shifts:
        raise ValueError("Inadmissible phase")
    return rotate(profile(w), shift), (shifts.index(shift) << 2) | tag(w)


def receive(rows, marker, mode="aligned"):
    shifts = OFFSETS[mode]
    if type(marker) is not int or not 0 <= marker < 4 * len(shifts):
        raise ValueError("Invalid phase code or selector")
    if len(rows) != 2 or any(len(row) != 6 for row in rows):
        raise ValueError("Two complete rows required")
    if any(type(x) is not int or not 0 <= x < N for row in rows for x in row):
        raise ValueError("Invalid reading")
    aligned = rotate(rows, -shifts[marker >> 2])
    w = invert(compact(aligned), marker & 3)
    if profile(w) != aligned:
        raise ValueError("Inconsistent rows")
    return w


def stats(keys):
    counts = Counter(keys)
    peak = max(counts.values())
    first = {}
    witness = None
    for w, key in enumerate(keys):
        if counts[key] == peak and peak > 1:
            if key in first:
                witness = [f"{first[key]:04X}", f"{w:04X}"]
                break
            first[key] = w
    return {"classes": len(counts), "ambiguous_words": N - sum(c == 1 for c in counts.values()),
            "max_words": peak, "first_pair_in_largest_group": witness}


def compare(rows):
    fields = [compact(r) for r in rows]
    marked = [q + (tag(i),) for i, q in enumerate(fields)]
    summary = {"compact": stats(fields), "compact_tagged": stats(marked)}
    summary["remove_one_field_with_tag"] = {
        label: stats([q[:i] + q[i + 1:] for q in marked]) for i, label in enumerate(FIELDS)
    }
    reduced = [r[:2] + r[3:] for r in fields]
    summary["seven_bare"] = stats(reduced)
    summary["seven_with_tag"] = stats([r + (tag(w),) for w, r in enumerate(reduced)])
    summary["max_candidates_for_missing_S00_low_2"] = max(map(len, OPTIONS.values()))
    summary["full_prefixes"] = {}
    for n in (1, 2, 3, 4, 5, 6):
        keys = [s[:n] + m[:n] for s, m in rows]
        summary["full_prefixes"][str(n)] = {
            "bare": stats(keys), "tagged": stats([r + (tag(w),) for w, r in enumerate(keys)])
        }
    return summary


def reject(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise AssertionError("Invalid input accepted")


def audit():
    if not __debug__:
        raise RuntimeError("Run without -O")
    rows = [profile(w) for w in range(N)]
    assert rows[0x033F] == ((0x033F, 0x3333, 0x3F03) * 2, (1, 1, 0x104) * 2)
    assert rotate(rows[0x033F], 2) == rows[0x3F0C]
    assert all(rows[w] == rows[0x03A3] for w in (0x03C3, 0x05A5, 0x05C5))
    assert tuple(tag(w) for w in (0x03A3, 0x03C3, 0x05A5, 0x05C5)) == (3, 1, 2, 0)

    result = compare(rows)
    assert result["compact_tagged"]["classes"] == N
    assert result["seven_with_tag"]["classes"] == N
    assert result["max_candidates_for_missing_S00_low_2"] == 3
    assert [k for k, v in result["remove_one_field_with_tag"].items()
            if v["classes"] == N] == ["S00_low_2"]
    for key, expected in (("bare", [128, 16, 8, 4, 4, 4]), ("tagged", [32, 4, 2, 1, 1, 1])):
        assert [x[key]["max_words"] for x in result["full_prefixes"].values()] == expected
    witness = (0x3003, 0x3005, 0x5003, 0x5005, 0xA003, 0xA005, 0xC003, 0xC005)
    assert len({(rows[w][0][:3], rows[w][1][:3]) for w in witness}) == 1
    result["three_phase_collision"] = [f"{w:04X}" for w in witness]
    result["fixtures"] = {
        f"{w:04X}": {"selector": f"{tag(w):02b}",
                     "aligned_fields": dict(zip(FIELDS, compact(rows[w]), strict=True))}
        for w in (0x033F, 0x3F0C, 0x03A3, 0x03C3, 0x05A5, 0x05C5)
    }

    for w, r in enumerate(rows):
        c = compact(r)
        assert invert(c, tag(w)) == w
        assert invert_seven(c[:2] + c[3:], tag(w)) == w
    result["compact_decodes"] = N
    result["seven_field_decodes"] = N

    runs = {}
    for mode, offsets in OFFSETS.items():
        bad = [-1, *range(4 * len(offsets), 2 ** WIDTH[mode] + 1)]
        for code in bad:
            reject(receive, rows[0], code, mode)
        for k in offsets:
            for w in range(N):
                r, code = send(w, mode, k)
                assert code < 2 ** WIDTH[mode]
                assert receive(r, code, mode) == w
        runs[mode] = {"bits": WIDTH[mode], "shifts": list(offsets),
                      "returns": len(offsets) * N, "invalid_codes_tested": bad}
    result["phase_tests"] = runs
    assert sum(t["returns"] for t in runs.values()) == 655360

    # A selector disambiguates a class. A changed selector may be valid
    # for another word. Compare all three other choices on full rows.
    classes = Counter(rows)
    rejected = changed = 0
    for w, r in enumerate(rows):
        for code in range(4):
            if code == tag(w):
                continue
            try:
                other = receive(r, code)
            except ValueError:
                rejected += 1
            else:
                assert other != w and rows[other] == r and tag(other) == code
                changed += 1
    assert rejected + changed == 3 * N
    assert changed == sum(k * (k - 1) for k in classes.values())
    result["changed_selectors_on_full_rows"] = {"rejected": rejected, "other_valid_word": changed}
    reject(send, 0, "station", 1)
    reject(invert, compact(rows[0]), 4)
    reject(invert_seven, (0,) * 7, -1)
    reject(receive, ((0,) * 6, (0,) * 5 + (1,)), 0)
    reject(receive, ((0,) * 6, (0,) * 5), 0)
    return result


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2, sort_keys=True))
