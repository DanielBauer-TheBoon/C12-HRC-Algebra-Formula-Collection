# Verification record

English edition 1.0.0-rc.1 · 22 December 2026

## What each run checks

| Local command | Evidence |
|---|---|
| python3 -B proofs/check.py | Fresh Lean 4.11.0 build in a temporary directory, 1,300 exact declaration names and dependency lists, 26 evaluated candidate cases |
| python3 -B examples/check.py --cross | Protected example, template runs, 356,138 ordered histories in three implementations, route changes and common rotations |
| python3 -B survey/check.py | Stored classes combined under three phase regimes, 13,824 summary values across 1,152 pairs and a D4 comparison |
| python3 -B lab/check.py --require-node | Exercises and controls, both six-observation decoders, full rows and deliberate changes of selector |
| python3 -B catalogue/check.py | All 412 addresses, 52 shared names, 200 examples, 686 linked declarations, exact replay propositions |
| node catalogue/test.js | Catalogue controls, records, search and pair output under a simulated document |
| python3 -B book/Membership.py | Agreement between the address condition and D4 generation on all 65,536 words |

The top-level command python3 -B verify.py --full also compares S00, M09 and the update computed in Lean with the corresponding program results for every word. With no existing cache the command starts with a full build. The separate proofs/check.py default always starts fresh.

## Interpreting a pass

The fresh source build returned 632 declarations with no axiom dependencies, 145 with propext only, four with Quot.sound only and 519 with both. No recorded declaration depends on sorryAx or Classical.choice. The 43 linter notices from the historical imports concern unused variables or simplifications. The register counts selected names. The 26 case evaluations do not certify completeness of an external generator.

The Python, C11 and JavaScript tests compare ordered records. The checks of ten versioned templates use one chosen rank for each word and mode, giving 122,880 cases, plus the 1,720 tests for the running example. Coverage of 4,060,623 packets across the six modes uses interval counts with endpoint checks. JavaScript controls were tested in a simulated document. This does not measure browser-specific rendering or screen-reader performance.

The compact record produces 58,564 distinct untagged profiles. The 196,608 deliberate substitutions of the phase-2 selector produced 15,120 alternate valid words. Repeating the test with full aligned observations and a phase-0 selector produced 3,600. These experiments count substitutions. They assume no probability model.

## Rebuild the reading editions

The book was typeset with Python, ReportLab 4.4.10, Liberation Serif, Liberation Sans, DejaVu Sans Mono and DejaVu Serif. The font paths in book/Typeset.py are for a Linux installation. This optional step is separate from the checks. Run in a working copy as it writes the reading files.

~~~sh
python3 -B book/Typeset.py
python3 -B book/Reading.py
~~~

SHA256SUMS.txt lists the shipped files other than itself. It checks consistency against the included manifest. An independently preserved copy of the external checksum file is needed to compare with a known distribution.
