# How many pairs separate all starts?

Run the following command at the root of the extracted edition with Python 3.10 or later. It uses the standard library, reads local files and writes the results to the terminal.

```sh
python3 -B survey/check.py
```

A reader and a method **separate** a collection of starts when each start gives a different joint reading. The pair is fixed before the observation. No rank or extra measurement is supplied.

| Starting words | Observations for each reader | Separating pairs out of 1,152 |
|---|---|---:|
| All 65,536 | Initial only | 436 |
| All 65,536 | Six aligned phases | 735 |
| The 2,048 D4 words | Six aligned phases | 750 |

A larger catalogue of possible starts can introduce new collisions. Thus 15 pairs distinguish all D4 words but lose that property when the domain expands to all 16-bit words.

## Calculation

1. **Construct the update.** Number the sites of the open 4 × 2 × 2 block in coordinate order. Each new bit is the parity of the occupied face neighbours. Check the return after six updates for every start.
2. **Read the supplied classes.** [Klassen.bin](../examples/Anwendung/Klassen.bin) contains 72 columns in the order S00–S23, M01–M48. A column has 65,536 little-endian unsigned 16-bit entries, indexed by start. These are class identifiers. For example, the update sends 0001 to 0016, but the M48 class of that unique input is represented by 0001.
3. **Compare partitions.** Give each distinct ordered row a label when it first appears in increasing start order. This removes arbitrary differences in the names of the classes. The 72 columns induce 33 distinct partitions after six aligned phases. The program checks them against [the book tables](../book/Reference/) and reuses a computed pair result only for the same two partitions, in either order.
4. **Allow a shared shift.** For a start and its two complete readings, shifting both rows by one position to the left gives the readings of the next state. Use the smallest joint label over shifts {0}, {0, 2, 4} or {0, 1, 2, 3, 4, 5}. Each list of shifts is closed under addition modulo six. Its minimum therefore identifies the whole orbit. Independent shifts of the two readers are excluded.
5. **Count the fibres.** Count distinct joint labels, singleton classes and the largest number of words with one label. If that largest number is 12, three bits distinguish at most eight choices and four distinguish sixteen. The least worst-case width is therefore four. These four quantities for each of the three shift conventions are compared against all 13,824 numeric cells in [pairs.csv](../catalogue/pairs.csv).

This test reconstructs the pair statistics from a supplied table. Reconstructing every single-reader definition from geometry is a separate task.

## What changes inside D4?

The program takes the 185 nonzero terms exposed by [hrcq15.py](../examples/Anwendung/hrcq15.py), closes them under exclusive or, and counts all shortest sets independently. Repeated terms would cancel. The empty set, singletons, pairs and triples cover the closure. For any shortest triple of distinct terms there are six possible orders.

Across 2,048 words there are 66,098 shortest sets and 356,138 shortest ordered sequences. Multiple sets occur for 1,758 words. Multiple orders occur for 1,862. The 104 additional ambiguous cases arise from ordering the terms of a single set.

Each start contributes once for each aligned pair. Counting each construction as another start would change the denominator.

| Identifiable without extra information | D4 word–pair cases |
|---|---:|
| Word and ordered construction | 180,750 |
| Word alone | 1,825,013 |
| Neither | 353,533 |
| Total | 2,359,296 |

The two quartets below have matching S00 and M09 readings within each row. S14 provides an independent way to distinguish candidates.

| Target | Aligned candidates | Membership |
|---|---|---|
| 05A5 | 03A3, 03C3, 05A5, 05C5 | All outside D4 |
| 53C5 | 33A5, 35A3, 53C5, 55C3 | All in D4 with twelve shortest orders each |

For 05A5, observing all three readers at phase zero leaves four candidates in the full space. The next phase leaves one. For the D4 quartet, the additional value S14[0] = 53C5 singles out 53C5 once both full rows have been read.
