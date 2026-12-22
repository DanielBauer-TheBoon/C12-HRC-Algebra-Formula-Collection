"""Reproduce the D4 membership test for The Language Tree.

This is an exhaustive arithmetic check, independent of the Lean proof checker.
The five output bits of syndrome are linear under XOR. The contributions
of addresses 0, 1, 2, 4 and 8 are independent, so their common kernel has
dimension 16 - 5 = 11. Eleven legal terms with distinct leading bits span
the kernel. The input file supplies the full list of 185 legal terms.
"""

import argparse
from pathlib import Path
import re

DEFAULT_TRACE = Path(__file__).resolve().parents[1] / "proofs" / "Trace.lean"
BASIS = (0x000F, 0x0033, 0x0055, 0x0096, 0x0330, 0x0550, 0x0960,
         0x1111, 0x2222, 0x4444, 0x8778)
S00 = (0, 1, 2, 3, 2, 3, 6, 7, 2, 9, 3, 11, 3, 13, 14, 15)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def terms(path):
    """Read the explicit Lean list. Reject expressions other than hex words."""
    source = path.read_text(encoding="utf-8")
    lists = re.findall(r"^def vocabulary\s*:\s*List Nat\s*:=\s*\[([^\]]*)\]",
                       source, re.MULTILINE)
    check(len(lists) == 1, "Expected exactly one vocabulary list")
    tokens = [part.strip() for part in lists[0].strip().rstrip(",").split(",")]
    check(all(re.fullmatch(r"0x[0-9A-Fa-f]{4}", s) for s in tokens),
          "Unexpected expression in the vocabulary")
    words = [int(s, 16) for s in tokens]
    check(len(words) == len(set(words)) == 185 and 0 not in words,
          "Expected 185 distinct nonzero terms")
    return words


def syndrome(w):
    """High bit gives parity. Low four bits give XOR of occupied addresses."""
    result = 0
    for i in range(16):
        if w & (0x8000 >> i):
            result ^= 16 + i
    return result


def span(generators):
    words = {0}
    for term in generators:
        words |= {w ^ term for w in words}
    return words


def step(w):
    """Take neighbour parity directly from open-block addresses."""
    new = 0
    for i in range(16):
        # The two short axes have one neighbour each, addressed by toggling
        # their coordinate bit. Moving one slice changes the address by four.
        adjacent = [i ^ 1, i ^ 2]
        if i >= 4:
            adjacent.append(i - 4)
        if i < 12:
            adjacent.append(i + 4)
        count = sum((w >> (15 - j)) & 1 for j in adjacent)
        new |= (count & 1) << (15 - i)
    return new


def observations(w):
    """S00 uses the printed substitution. M09 retains maximal occupied sites."""
    symbols = sum(S00[(w >> k) & 15] << k for k in (0, 4, 8, 12))
    points = [(i // 4, (i // 2) % 2, i % 2) for i in range(16)
              if w & (0x8000 >> i)]
    maxima = sum(0x8000 >> (4*x + 2*y + z) for x, y, z in points
                 if not any((x, y, z) != (a, b, c) and x <= a and y <= b and z <= c
                            for a, b, c in points))
    return symbols, maxima


def profile(w):
    rows = {}
    for phase in range(6):
        rows[f"S00[{phase}]"], rows[f"M09[{phase}]"] = observations(w)
        w = step(w)
    return rows


def main(path):
    vocabulary = terms(path)
    check(len(span([16 + i for i in (0, 1, 2, 4, 8)])) == 32,
          "The parity and address equations must be independent")
    check(all(syndrome(w) == 0 for w in vocabulary),
          "Some vocabulary term violates an equation")
    check(set(BASIS) <= set(vocabulary), "A generator is missing")
    check(len({w.bit_length() for w in BASIS}) == 11,
          "The generators must have distinct leading bits")
    d4 = span(vocabulary)
    kernel = {w for w in range(65536) if syndrome(w) == 0}
    check(span(BASIS) == d4 == kernel and len(d4) == 2048,
          "The three descriptions of D4 differ")
    print("185 terms, 11 generators, 2,048 D4 words. All 65,536 membership tests agree.")

    for w, expected in ((0x05A5, 2), (0x53C5, 0)):
        s = syndrome(w)
        check(s == expected and (w in d4) == (expected == 0), "Wrong membership")
        print(f"{w:04X}   parity {s >> 4}   address XOR {s & 15:X}   "
              f"{'inside' if w in d4 else 'outside'} D4")

    target = profile(0x033F)
    check(0x033F in d4, "Expected 033F in D4")
    # Disjoint disagreement sets force at least three reader-phase slots.
    required = set()
    for w, expected in (
        (0xC3FF, {f"S00[{t}]" for t in range(6)}),
        (0x03CF, {"M09[1]", "M09[5]"}),
        (0x0C3F, {"M09[2]", "M09[4]"}),
    ):
        rival = profile(w)
        diff = {j for j in target if target[j] != rival[j]}
        check(w in d4 and diff == expected and required.isdisjoint(diff),
              f"Invalid witness {w:04X}")
        required |= diff
        print(f"{w:04X}   differs from 033F at " + ", ".join(sorted(diff)))
    selected = ("S00[0]", "M09[2]", "M09[5]")
    check(tuple(target[j] for j in selected) == (0x033F, 0x0104, 0x0104),
          "The reference readings changed")
    survivors = set()
    for w in d4:
        row = profile(w)
        if all(row[j] == target[j] for j in selected):
            survivors.add(w)
    check(survivors == {0x033F}, "Three selected slots fail to isolate 033F")
    print("Exactly three slots isolate 033F among D4 starts without other data.")

    # Membership is an input condition. The update acts on all 16-bit words.
    check(0x0033 in d4 and step(0x0033) == 0x03CC and 0x03CC not in d4,
          "The boundary example changed")
    states = {w: w for w in d4}
    totals = []
    for phase in range(7):
        if phase:
            states = {w: step(v) for w, v in states.items()}
        totals.append(sum(v in d4 for v in states.values()))
    check(totals == [2048, 256, 256, 2048, 256, 256, 2048], "Unexpected orbit counts")
    check(all(w == v for w, v in states.items()), "A D4 word failed to return")
    print("D4 starts still or again in D4 at phases 0 to 6:", *totals)
    print("PASS")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trace", type=Path, default=DEFAULT_TRACE,
                        help="location of the Lean vocabulary source")
    main(parser.parse_args().trace)
