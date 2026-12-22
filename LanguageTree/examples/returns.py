"""Small counterexamples and a complete change-of-order test for the D4 catalogue."""
from collections import Counter
from itertools import combinations, permutations
from hashlib import sha256
from functools import reduce
from operator import xor
from Anwendung import hrcq15 as history, hrcq16 as reading, kette16 as joined
from Anwendung import schutz17 as guard, texte

# Canonical SHA-256 of the LF-terminated stream shared with C11 and JS.
ORDER_DIGEST = "73b3d0890cf9dac971e905bc5dc1a478aa239ffc1c875e7edd9654c6deeefab6"

PAIR = ("S00", "M09")


def rotate(rows, shift):
    """Both rows move by the same number of places, with wraparound."""
    return tuple(row[shift:] + row[:shift] for row in rows)


def test_examples():
    # The four rows are grouped by their unordered terms in HRCQ-015.1.
    grouped = [history.unpack(history.at("5005", i)) for i in range(4)]
    lexical = sorted(grouped)
    assert [lexical.index(h) for h in grouped] == [0, 2, 1, 3]
    assert history.expression(grouped[1]) == "5555 ⊕ 0550"
    assert history.expression(lexical[1]) == "0AA0 ⊕ 5AA5"
    print("5005   rank 01 in grouped order  ", history.expression(grouped[1]))
    print("5005   rank 01 in lexical order  ", history.expression(lexical[1]))

    def candidates(w):
        return reading.candidates(PAIR, reading.observe(w, PAIR))

    outside = candidates("05A5")
    assert outside == ("03A3", "03C3", "05A5", "05C5")
    assert all(history.base.anker(w) != 0 for w in outside)
    inside = candidates("53C5")
    assert inside == ("33A5", "35A3", "53C5", "55C3")
    assert all(history.count(w) == 12 for w in inside)
    print("05A5   unrestricted class outside D4  ", *outside)
    print("53C5   class inside D4                ", *inside)
    # The rank across the whole class is 2 × 12 + 0. Keep it separate
    # from the local rank of 0 within the endpoint 53C5.
    record = history.at("53C5", 0)
    packet = joined.pack(record, PAIR)
    assert packet.side == "011000" and record.side == "0000"
    assert joined.unpack(packet) == record
    assert history.expression(history.unpack(record)) == "0069 ⊕ 53AC"
    print("53C5   class rank", packet.side, "→ local rank", record.side,
          "→", history.expression(history.unpack(record)))
    triples = [(w, i, route) for w in inside for i in range(history.count(w))
               for route in ["S00", "S05"]]
    selected = [t for t in triples if reading.observe(t[0], ("S14",))[0][0] == 0x53C5]
    ranked = [t for t in selected if t[1] == 0]
    routed = [t for t in ranked if t[2] == "S00"]
    assert list(map(len,(triples, selected, ranked, routed))) == [96,24,2,1]
    assert routed == [("53C5", 0, "S00")]
    print("53C5   triples after each condition     96 → 24 → 2 → 1")

    # A previous reader is a separate choice. Dropping the previous group
    # makes all 24 of these paths agree at their final reading packet.
    starts = [reading.pack("033F", (f"S{i:02}",)) for i in range(24)]
    ends = [reading.reencode(p, ("M09",)) for p in starts]
    assert all(reading.undo(e) == s for e,s in zip(ends, starts, strict=True))
    assert len(set(ends)) == 24
    assert len({reading.reencode(p, ("M09",), remember=False) for p in starts}) == 1

    # A common cyclic shift can also produce a different legal D4 endpoint.
    # This experiment uses the full rows and a joint construction rank.
    p = joined.pack(history.at("033F", 1), PAIR)
    assert p.side == "01"
    output = []
    for k in range(6):
        moved = p._replace(values=rotate(p.values, k))
        assert rotate(moved.values, -k) == p.values
        try:
            back = joined.unpack(moved)
        except ValueError:
            output.append("rejected")
        else:
            assert joined.pack(back, PAIR) == moved
            assert back.side == "01"
            if k % 3 == 2:
                assert history.expression(history.unpack(back)) == "3C3C ⊕ 0330"
            output.append(back.end)
    assert output == ["033F", "rejected", "3F0C"] * 2
    print("033F   common offsets 0 to 5           ", *output)
    # Two gaps are admissible without a visible error. Adding one visible
    # error makes the requested uniform guarantee impossible.
    assert guard.restore("?00?11", 2, errors=0) == "01"
    assert guard.candidates("?00?10", 2, errors=1) == ("00", "01")


def fixed_route():
    """Recover a full previous packet under a known path, without a route field."""
    for x in range(65536):
        original = reading.pack(x, ("S00",))
        switched = reading.reencode(original, ("M09",), remember=False)
        back = reading.reencode(switched, ("S00",), remember=False)
        assert not switched.route and not back.route and back == original
    print("Fixed S00 → M09 → S00 restored all 65,536 packets.")


def template_test():
    """Try one reproducible rank per word and mode across the ten templates."""
    tests = 0
    for word in joined._legal():
        for mode in history.MODES:
            rank = (19 * int(word, 16) + 17) % history.count(word, mode)
            record = history.at(word, rank, mode)
            english = texte.render(record)
            for key in texte.PACKS:
                line = texte.translate(english, key)
                assert texte.parse(line) == record
                assert texte.translate(line, "core.en@1") == english
                tests += 1
    assert tests == 122880
    print("All 122,880 sampled template round trips passed.")


def lexical_test():
    """Enumerate unsorted term sets independently, then rank their permutations."""
    shortest = {}
    # Repeating any term twice would cancel the pair, contradicting minimality.
    # Include the empty history explicitly by starting with combinations of size 0.
    for depth in range(4):
        for terms in combinations(sorted(history.NAMES), depth):
            end = reduce(xor, terms, 0)
            rows = shortest.setdefault(end, [])
            if not rows or len(rows[0]) == depth:
                rows.append(terms)
    assert set(shortest) == {x for x in range(65536) if history.base.anker(x) == 0}
    assert len(shortest) == 2048
    totals, changed = Counter(), Counter()
    stream = sha256(b"HRCQ-015.1 order\n")
    stream.update((" ".join(f"{n:04X}" for n in sorted(history.NAMES)) + "\n").encode())
    unused = 0
    ambiguous_set = ambiguous_order = 0
    for end, groups in sorted(shortest.items()):
        lexical = sorted(p for group in groups for p in permutations(group))
        ranks = {terms: i for i, terms in enumerate(lexical)}
        n = len(lexical)
        assert n == len(ranks) == history.count(end)
        assert len(groups) == history.count(end, "set")
        ambiguous_set += len(groups) > 1
        ambiguous_order += n > 1
        depth = len(lexical[0])
        totals[depth] += n
        unused += (1 << (n-1).bit_length()) - n
        seen = set()
        for i in range(n):
            packet = history.at(end, i)
            terms = tuple(int(s.word, 16) for s in history.unpack(packet).steps)
            words = " ".join(f"{t:04X}" for t in terms) or "-"
            stream.update(f"{end:04X} {packet.side or '-'} {words}\n".encode())
            j = ranks[terms]
            assert j not in seen
            seen.add(j)
            changed[depth] += j != i
            assert lexical[j] == terms and history.pack(lexical[j]) == packet
    stream.update(f"unused {unused}\n".encode())
    assert unused == 177344 and stream.hexdigest() == ORDER_DIGEST
    assert (ambiguous_set, ambiguous_order) == (1758, 1862)
    assert totals == {0:1, 1:185, 2:19760, 3:336192}
    assert changed == {0:0, 1:0, 2:16125, 3:334712}
    print(f"D4     {sum(totals.values()):,} ordered histories round-trip, "
          f"{sum(changed.values()):,} change rank.")


def phase_test():
    """Count all D4 ranks by intersecting the legal intervals at each orientation."""
    expected = {
        "set": (66098, 40663, 6), "order": (356138, 189303, 6),
        "tree": (692330, 362967, 6), "set_id": (168239, 108275, 4),
        "order_id": (937757, 549795, 4), "tree_id": (1840061, 1072803, 4)
    }
    groups = joined._classes(PAIR)
    total = unique = 0
    print("Mode          Legal packets     Unique    Ambiguous    Maximum")
    for mode in history.MODES:
        lengths = {o: joined._plan(PAIR, o, mode)[1][-1] for o in groups}
        hist = Counter()
        for original, n in lengths.items():
            width = (n-1).bit_length()
            # A legal rank is in [0, n). Repeated rotations contribute once.
            # Two distinct observed profiles cannot encode the same unshifted
            # word. Every accepted orientation therefore gives a distinct result.
            variants = {rotate(original, k) for k in range(6)}
            ends = []
            for v in variants:
                m = lengths.get(v, 0)
                accepted = min(n,m) if m and (m-1).bit_length() == width else 0
                if accepted:
                    ends.append(accepted)
                for r in {0, n-1, accepted-1, accepted}:
                    if not 0 <= r < n:
                        continue
                    side = format(r, f"0{width}b") if width else ""
                    query = joined.Joined(joined.VERSION, PAIR, v, mode, side)
                    try:
                        decoded = joined.unpack(query)
                    except ValueError:
                        assert r >= accepted
                    else:
                        assert r < accepted
                        assert joined.pack(decoded, PAIR) == query
                        assert (decoded.end in groups[original]) == (v == original)
            first = 0
            for last in sorted(set(ends)):
                hist[sum(limit > first for limit in ends)] += last - first
                first = last
            assert first == n
        count = sum(hist.values())
        assert (count, hist[1], max(hist)) == expected[mode]
        total += count
        unique += hist[1]
        print(f"{mode:12} {count:14,} {hist[1]:10,} {count-hist[1]:12,} {max(hist):10}")
    assert (total, unique, total-unique) == (4060623, 2323806, 1736817)
    print(f"{'All modes':12} {total:14,} {unique:10,} {total-unique:12,}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    test_examples()
    fixed_route()
    template_test()
    lexical_test()
    phase_test()
