# The Language Tree · Worked examples

Daniel Bauer · 1.0.0-rc.1

Extract the directory and open [index.html](index.html) locally in a browser with JavaScript enabled. Each page contains its own data and code. Use the links across the top to move between activities. English opens first. The **Deutsch** button switches the interface to German.

## Follow one word through three questions

1. **[Order](index.html)**. Choose rank `01`. The two terms `0330 ⊕ 000F` give `033F`. Select **Three selected values** and use six phases. The three observations isolate this word among all 65,536 possible starts. Lower the phase count to five and watch a rival appear. Restore six phases, then try **One gap and one error**. The protected rank `100111` can be recovered from `?00110`. The known location of the gap matters.
2. **[Three returns](returns.html)**. In T01, two routes survive even though both the word and the ordered pair are known. Compare T03, T04 and T05 to see how a required declaration, an independent witness and a contradiction affect that conclusion. In T14 a rank across several words narrows the possible word retrospectively. This activity displays precomputed counts. Run [Cases.py](Cases.py) to reproduce them.
3. **[Measurements](measurements.html)**. Keep `033F` in **Six in four**. Under the candidate list, change the selector from `10` to `00`. Exactly the same readings now give `035F`. Try `01` to see an incompatible choice. Then enter `3003` and compare **Three pairs** with **Four pairs**.

### Why different bit patterns appear

| Field | Example | Meaning |
|---|---|---|
| Local construction rank | `01` | Select the second of four shortest ordered pairs for `033F` in catalogue order. |
| Protected rank | `100111` | Encode the two rank bits for repair of at most one known gap and one visible error in this exercise. |
| Word selector at phase 0 | `11` | Select `033F` in the complete aligned profile format. |
| Word selector at phase 2 | `10` | Select `033F` in the early six-slot format. |
| Earlier reader | `S00` or `S05` | T01 permits either. An independent record can resolve the route. |

The construction rank belongs to the D4 vocabulary. The word selector belongs to the full 16-bit measurement space. Keep the two separate. The first exercise uses three specific observations to identify one chosen word. The six-slot rule covers **every** word with one fixed selection of S00 and M09 measurements and at most two additional bits. It assumes a known common start. It minimizes the number of slots and the length of the initial observation window under those conditions. The displayed field widths use 50 bits in total.

## Compute a return in Python

From this directory, in Python 3.10 or later, run the following.

```python
from Joint import six, inverse

record, selector = six(0x033F, "early")
assert record == (0x3F03, 0x033F, 1, 1, 4, 1)
assert selector == 0b10
assert inverse(record, selector, "early") == 0x033F
assert inverse(record, 0b00, "early") == 0x035F
```

[Joint.py](Joint.py) offers two six-slot formats. The early format keeps full S00 at phases 2 and 3 along with the low hexadecimal digit of M09 at phases 0, 1, 2 and 3. The late format keeps full S00 at phases 0 and 1 and the low digit of M09 at phases 0, 1, 4 and 5. The late selector uses phase 0. Both formats number bits from the right, starting at zero.

[Direct.py](Direct.py) provides the complete two-row protocol. Its `send` and `receive` functions accept `aligned`, `station` and `free` modes. In station mode, the known start and last station fix the parity of the shift under the one-phase-per-transition rule. Normalize that parity first. The remaining shift is 0, 2 or 4. In free mode both rows can share any one of the six shifts. Realign the complete rows before taking a short selection.

| Field changed | Alternate words accepted | Incompatible changes rejected | Total deliberate changes |
|---|---:|---:|---:|
| Complete rows, phase-0 selector | 3,600 | 193,008 | 196,608 |
| Early six slots, phase-2 selector | 15,120 | 181,488 | 196,608 |

For each input, the test substitutes each of the three other selector values once. These counts describe the finite test. They imply no real-world error probability. The early six slots partition all starts into 51,984 singletons, 6,384 pairs and 196 groups of four. Each pair allows two directed changes and each group of four allows twelve. This gives 15,120 accepted changes independently of the direct decoder loop.

## Reproduce the checks

Run from the root of the extracted source tree.

```sh
python3 -B lab/check.py --require-node
```

The Python checks need only the standard library. Node.js runs the three JavaScript checks without third-party packages. Omit `--require-node` to permit an explicit skip if Node.js is unavailable. Use `--quick` to omit the large Python sweeps. Leave Python assertions enabled.

- The first page tests all four ordered pairs and all 172 rank repairs within the stated error budget.
- The second page checks all 26 cases, including 218 compatible triples counted across the cases. [cases.json](cases.json) stores each finite question, with decimal integers for word and class values, ordered reader groups, optional rank and route conditions and any explicit links between them. The 185 keys in [terms.txt](terms.txt) are the nonzero vocabulary in ascending hexadecimal order. The replay enumerates the 2,048 D4 words with zero syndrome. It uses direct definitions for the four measurement keys S00, S14, M01 and M09. The route catalogues are explicit assumptions. The pair search is limited to the surviving words in these examples, all of which require exactly two terms.
- The third page checks six observation formats against every 16-bit input. The Python loops exercise 131,072 six-slot returns and 655,360 phase-aware returns, then test the two substitution sets above. The Node tests simulate page controls and independently reconstruct the geometric update and M09 values. They do not measure browser layout.

The mathematical proofs are in [the Lean project](../proofs/). The executable checks exercise these implementations separately. The two fixed sentence templates demonstrate round-trip translation within their defined vocabulary.
