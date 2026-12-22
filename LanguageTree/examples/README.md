# Reading a word, a construction and a route

The Language Tree · Daniel Bauer · English edition 1.0.0-rc.1

Run these commands in the `examples` directory with Python 3.10 or later. The reference programs use the standard library. Keep the adjacent `proofs` directory in place for the comparison with the term list in [Trace.lean](../proofs/Trace.lean). A compiled Lean project is optional.

## Start with three observations

```sh
python3 -B Example.py
```

The receiver begins with 65,536 possible words. It knows the readers, the open boundary, the phase labels, the catalogue and its ordering convention. The observations reduce the possibilities as follows.

| Given | Candidates left |
|---|---:|
| S00 at phase 0 gives 033F | 16 |
| M09 at phase 2 gives 0104 | 4 |
| M09 at phase 5 gives 0104 | 1 |

The remaining word is `033F`. Four shortest ordered constructions yield it. For the damaged history field `?00110`, the decoder restores `100111` and reads rank `01`. This reconstructs the ordered pair `0330 ⊕ 000F`. The decoder then writes a controlled English sentence, changes the labels to German and returns to English.

That rank chooses a construction. The two-bit selector in the [measurement exercise](../lab/measurements.html) chooses a **word**. The selector values for this example are `11` at the start and `10` after two updates. Neither replaces the construction rank.

## Reproduce the checks

```sh
python3 -B check.py
```

This runs the three commands below. Each can also be run on its own. Leave assertions enabled.

| Command | What it checks |
|---|---|
| `python3 -B Example.py --check` | All 185 terms against Lean source, the four pairs for 033F, prefix counts, and 1,720 trials from four ranks, 43 allowed damage patterns and ten templates. |
| `python3 -B scan.py` | The M48 update against explicit coordinate neighbours at every start. Every selection of zero through three S00/M09 slots is tried for 033F. The six successful triples each contain M09 at phases 2 and 5 plus one S00 slot. |
| `python3 -B returns.py` | The examples below, all 65,536 fixed-route round trips, 122,880 template trials, the lexical reordering and the six possible common phase shifts. |

### Cases to inspect in returns.py

- **5005.** Rank `01` denotes `5555 ⊕ 0550` under the grouped order and `0AA0 ⊕ 5AA5` under the lexical order. Recover the actual sequence before changing the numbering. Among 356,138 shortest ordered histories, 350,837 change rank. All return to the original packet after conversion back.
- **05A5 and 53C5.** Both six-phase measurement profiles admit four starting words. The quartet for 05A5 lies outside the D4 catalogue. Each member of the quartet for 53C5 has twelve shortest ordered histories. Given two possible routes per construction, the 96 triples narrow to 24 with S14 at phase zero, to two with local rank `0000` and to one with predecessor S00. Alternatively the joint rank `011000` selects 53C5 and its construction. A further condition is still needed to identify the route.
- **033F.** Shift both complete rows two places to the left without changing the joint construction rank. The combined reader accepts `3F0C` and reconstructs `3C3C ⊕ 0330`. This is the consequence of an uncalibrated origin. For a known offset, undo the rotation first.
- **Fixed route.** All S00 packets re-encode through M09 and return when both parties know the plan and all required local fields survive. A final M09 packet with no route can also have 24 different S predecessors. The intended route and the route actually taken are separate questions.

The phase count uses intervals. For a given observation profile and mode, the legal joint ranks are the integers from zero through the number of constructions minus one. A shifted profile accepts their common initial interval only when the two field widths agree. The program counts these intervals and tests their endpoints with the decoder. Repeated profiles count once. This accounts for 4,060,623 packets across the six modes. Of these, 2,323,806 have one possible return and 1,736,817 have more than one under unknown common rotation. These counts apply to the S00/M09 pair and the specified D4 packets.

## Compare implementations

With Node.js 18 or later and a C11 compiler available as `cc`, run the extended check.

```sh
python3 -B check.py --cross
```

Python, JavaScript and C11 independently produce the same ordered transcript of 356,138 records. Their SHA-256 digests are compared to one shared reference. The C program also checks all 177,344 unused rank patterns at the assigned widths. JavaScript tests the first and last ranks in each of the five other modes at every D4 endpoint.

The standalone [C11 example](Anwendung/order15.c) accepts an intact endpoint and a rank in `order` mode. On a POSIX system try the following.

```sh
cc -std=c11 -O2 Anwendung/order15.c -o /tmp/hrcq-order15
/tmp/hrcq-order15 encode 0330 000F
/tmp/hrcq-order15 decode 033F 01
```

To compare all 65,536 S00, M09 and M48 values with compiled Lean functions, build the [Lean project](../proofs/) first. With Lean 4.11.0 and Lake on the path, run `python3 -B scan.py --lean`. The combined command `python3 -B check.py --cross --lean` includes every optional check above.

## Files and conventions

The original directory name `Anwendung` means “application”. The file names preserve the dependency order of the reference programs.

| File in Anwendung | Purpose |
|---|---|
| [Plaene.json](Anwendung/Plaene.json) and [hrcq14.py](Anwendung/hrcq14.py) | Family membership, D4 generators and the check for a legal D4 endpoint. Some diagnostics in the original helper are in German. |
| [hrcq15.py](Anwendung/hrcq15.py) and [hrcq15.js](Anwendung/hrcq15.js) | Six modes for describing shortest histories. [check.js](check.js) builds the JavaScript vocabulary from the same family table. |
| Klassen.bin and [hrcq16.py](Anwendung/hrcq16.py) | Seventy-two consecutive columns of 65,536 unsigned 16-bit integers in little-endian order, first S00 through S23 and then M01 through M48. The module checks the table digest before use. |
| [kette16.py](Anwendung/kette16.py) | Combined D4 rank for an observation profile and a history mode. |
| [schutz17.py](Anwendung/schutz17.py) | Known gaps and wrong visible bits in the history field. The recovery rule requires twice the number of allowed errors plus the number of gaps to be less than four. |
| [Sprachen.json](Anwendung/Sprachen.json) and [texte.py](Anwendung/texte.py) | Ten versioned writing templates and their parser. |

The template check samples one rank per D4 word and mode, using the remainder of 19 times the word value plus 17 divided by the number of legal ranks. Each trial renders and parses a fixed-format record and returns to English. It checks field preservation. The meaning and style of free prose are outside these tests.

The empty construction is printed as ∅. In the text templates an en dash (–) denotes a side field of zero width. The JSON representation uses the empty string. The C command uses the ASCII hyphen (`-`) for an empty field or sequence. In named histories a slash separates a family code from a term.
