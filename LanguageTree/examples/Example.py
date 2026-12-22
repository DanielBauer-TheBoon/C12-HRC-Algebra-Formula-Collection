"""Reproduce the worked example with the Python reference readers.

Run with Python 3.10 or later, from the examples folder.
    python3 -B Example.py
    python3 -B Example.py --check

The receiver knows the block layout, update, vocabulary, code and order
convention. Its only data are three intact class IDs and one noisy word.
The separate checks below compare the reconstruction with known answers.
"""

import argparse
from collections import Counter
from pathlib import Path
import re

from Anwendung import hrcq15 as history
from Anwendung import hrcq16 as observations
from Anwendung import schutz17 as guard
from Anwendung import texte


PAIR = ("S00", "M09")
TRIO = PAIR + ("S14",)
EN, DE = "core.en@1", "core.de@1"
# Each record gives the reader, zero-based phase and measured class ID.
SLOTS = (("S00", 0, 0x033F), ("M09", 2, 0x0104), ("M09", 5, 0x0104))
RECEIVED = "?00110"


def narrow(table, slots):
    """Keep every start that agrees with all the slots seen so far."""
    live = range(len(table))
    for reader, phase, value in slots:
        column = PAIR.index(reader)
        live = [x for x in live if table[x][column][phase] == value]
        yield live


def recover_history(word, received):
    """The rank selects an ordered history for the already recovered word."""
    rank = guard.restore(received, history.bits(word, "order"))
    packet = history.at(word, int(rank, 2), "order")
    if packet.side != rank:
        raise ValueError("Noncanonical rank")
    return packet


def example(table):
    print("Candidate starts from 65,536 possible words")
    stages = list(narrow(table, SLOTS))
    for (reader, phase, value), live in zip(SLOTS, stages, strict=True):
        print(f"  {reader}[{phase}] = {value:04X}   {len(live):2d} left")
    if len(stages[-1]) != 1:
        raise ValueError("The observations did not isolate one start")
    start, = stages[-1]
    word = f"{start:04X}"
    # Pick a rival surviving the first two slots, without knowing its ID.
    rival = next(x for x in stages[-2] if x != start)
    print(f"  Rival {rival:04X} gives M09[5] = {table[rival][1][5]:04X}")
    print(f"  Recovered {word} with {history.count(word)} shortest ordered histories")

    packet = recover_history(word, RECEIVED)
    steps = history.unpack(packet)
    print(f"  {RECEIVED} -> {guard.protect(packet.side)} -> rank {packet.side}")
    print(f"  {history.expression(steps)} = {word}\n")

    english = texte.render(packet, EN)
    german = texte.translate(english, DE)
    returned = texte.translate(german, EN)
    print(english, german, returned, sep="\n")
    if returned != english or texte.parse(returned) != packet:
        raise ValueError("The text round trip failed")
    return packet


def check_readings(table):
    """Count surviving starts after every full prefix, including phase zero."""
    for j, counts in enumerate(((16,)*6, (32768,16384,512,512,512,64))):
        assert tuple(sum(row[j][:n] == table[0x033F][j][:n] for row in table)
                     for n in range(1,7)) == counts
    for phase, found in [(2,[0x33F,0x35F,0x3AF,0x3CF]),(5,[0x33F,0x53F,0xA3F,0xC3F])]:
        assert [x for x,row in enumerate(table) if row[0][0]==0x33F and row[1][phase]==0x104] == found
    expected = {
        (0x033F, PAIR): ((16, 8, 2, 2, 2, 1), ("033F",)),
        (0x05A5, PAIR): ((32, 4, 4, 4, 4, 4), ("03A3", "03C3", "05A5", "05C5")),
        (0x033F, TRIO): ((1, 1, 1, 1, 1, 1), ("033F",)),
        (0x05A5, TRIO): ((4, 1, 1, 1, 1, 1), ("05A5",)),
    }
    for (word, readers), (sizes, final) in expected.items():
        target = table[word][:len(readers)]
        live = range(len(table))
        counts = []
        for phase in range(6):
            live = [x for x in live if all(table[x][k][phase] == row[phase]
                                           for k, row in enumerate(target))]
            counts.append(len(live))
            if word == 0x033F and readers == PAIR and phase == 4:
                assert live == [0x033F, 0x035F]
        assert tuple(counts) == sizes
        assert tuple(f"{x:04X}" for x in live) == final
        assert observations.candidates(readers, target) == final
        p = observations.pack(word, readers)
        assert p.side == ("10" if len(final) == 4 else "")
        assert observations.unpack(p) == f"{word:04X}"
        print(f"  {word:04X} {'+'.join(readers):11s}", *counts, "->", *final)

    # Count distinct full records separately from the size of any one class.
    for readers, expected_counts in (
        (PAIR, (24291, 53322, 58135, 61268, 62716, 63844)),
        (TRIO, (47820, 64994, 65408, 65536, 65536, 65536)),
    ):
        sizes = []
        for n in range(1, 7):
            classes = Counter(tuple(row[:n] for row in rows[:len(readers)])
                              for rows in table)
            sizes.append(len(classes))
        assert tuple(sizes) == expected_counts
        histogram = Counter(classes.values())
        assert histogram == ({1: 62224, 2: 1584, 4: 36} if readers == PAIR else {1: 65536})
        print(f"  Distinct records with {'+'.join(readers)}", *sizes)


def damaged_words(code):
    """Return all placements with at most one flip and at most one gap."""
    choices = [()] + [(i,) for i in range(len(code))]
    for flip in choices:
        for gap in choices:
            if not flip or flip != gap:
                yield guard.damage(code, flip, gap)


def check_histories(word):
    source = (Path(__file__).resolve().parents[1] / "proofs" / "Trace.lean").read_text(encoding="utf-8")

    def lean_list(name):
        body = source.split(f"def {name} : List ", 1)[1].split("[", 1)[1].split("]", 1)[0]
        return tuple(int(h, 16) for h in re.findall(r"0x[0-9A-Fa-f]+", body))

    vocabulary = lean_list("vocabulary")
    assert len(vocabulary) == 185 and vocabulary == tuple(sorted(history.NAMES))
    target = int(word, 16)
    assert target not in vocabulary
    pairs = [(a, b) for a in vocabulary for b in vocabulary if a ^ b == target]
    assert tuple(x for pair in pairs for x in pair) == lean_list("rows")
    assert len(pairs) == history.count(word) == 4
    print("  All 185 terms and four ordered pairs agree with Trace.lean")

    total = 0
    assert len(texte.PACKS) == 10
    for i, pair in enumerate(pairs):
        original = history.at(word, i)
        assert original.side == f"{i:02b}"
        english = texte.render(original, EN)
        noisy = list(damaged_words(guard.protect(original.side)))
        assert len(set(noisy)) == len(noisy) == 43
        for received in noisy:
            restored = recover_history(word, received)
            assert restored == original
            steps = history.unpack(restored)
            assert tuple(int(s.word, 16) for s in steps.steps) == pair
            assert history.repack(steps) == original
            for key in texte.PACKS:
                line = texte.translate(english, key)
                assert texte.parse(line) == restored
                assert texte.translate(line, EN) == english
                total += 1
    assert total == 1720
    print(f"  PASS   4 ranks x 43 damage placements x 10 templates = {total:,} round trips")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="run the extended comparisons")
    args = parser.parse_args()
    if args.check and not __debug__:
        parser.error("The checks require Python assertions. Remove -O or -OO.")
    readers = TRIO if args.check else PAIR
    table = [observations.observe(x, readers) for x in range(65536)]
    packet = example(table)
    if args.check:
        assert packet == history.pack(["0330", "000F"], "order")
        assert [len(row) for row in narrow(table, SLOTS)] == [16, 4, 1]
        print("\nChecks for prefixes of length 1 through 6")
        check_readings(table)
        check_histories(packet.end)


if __name__ == "__main__":
    main()
