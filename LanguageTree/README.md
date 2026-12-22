# The Language Tree

*Recovering Words, Constructions and Routes*  
Daniel Bauer · HRC-Q · English edition 1.0.0-rc.1 · 22 December 2026

[Read the book (PDF)](book/The_Language_Tree.pdf) · [Plain text](book/The_Language_Tree.txt) · [Catalogue](catalogue/README.md) · [Examples](examples/README.md) · [Lean proofs](proofs/README.md)

Four ordered pairs give the same result. One of them is **0330 ⊕ 000F = 033F**. Suppose the receiver has three observations, a message with a missing bit, and one wrong visible bit. Can it recover the word, the ordered pair and the route by which the pair arrived?

The first two questions have a unique answer in the running example. Two possible routes can still lead to exactly the same record. The book develops a way to ask all three questions together, then changes the problem to recovering every word in an open 4 × 2 × 2 block.

## Read and experiment

Download and extract the complete edition. Open [index.html](index.html) locally to start. The offline pages need no server. For access by headings, use the [continuous reading edition](book/reading.html). The plain text follows all 44 printed pages.

| Start here | Try this |
|---|---|
| [Order and repair](lab/index.html) | Recover rank 01 from `?00110` and put the two terms back in their original order. |
| [Three return questions](lab/returns.html) | Compare a claim about a route with independent evidence for that route. |
| [Six observations](lab/measurements.html) | Change the phase-2 selector from 10 to 00. The same six readings now select 035F. |
| [Reference catalogue](catalogue/index.html) | Search for M09. Two different uses become clear when the collection names are supplied. |
| [Survey](survey/README.md) | Recompute how many of the 1,152 pairs separate every start. |
| [Proof register](proofs/Register.csv) | Follow an entry to its Lean statement, source line and axiom dependencies. |

## What has been established

- **One target.** [Observation](proofs/Observation.lean) isolates 033F among all 65,536 starts with three labelled slots and proves that two are insufficient, without a selector.
- **Every target.** [Joint.both](proofs/Joint.lean) gives one schedule of six fixed S00 and M09 observations in phases 0–3. With at most two extra selector bits both the number of slots and the prefix length are minimal in the specified model. This assumes a known common phase origin and intact observations. The displayed field widths total 50 bits. The minimum concerns observation slots. Storing the input word directly takes 16 bits.
- **Uncertain origin.** [Adaptive.exactWidths](proofs/Adaptive.lean) gives minimum additional word fields of 2, 4 and 5 bits for full paired rows with known, even or freely varying common shifts.
- **Joint evidence.** [JointReturn.exactlySeven](proofs/JointReturn.lean) characterizes the seven possible status triples when each admissible construction determines one word. An unknown route is left unresolved when the evidence permits several histories.

The proof register names 1,300 declarations, including prerequisites, earlier checks, examples and lemmas. The companion contains the 200 finite tests from the formula table, their replay and the individual equivalences. The [measurement survey](survey/README.md) uses the supplied class table. The D4 membership criterion on page 40 is accompanied by a [separate exhaustive check](book/Membership.py).

### Boundaries

Changing a selector can select another valid word. The history repair guarantee concerns the protected rank under a specified error budget. The ten writing templates handle structured sentences. The four lookup languages in the formula table are titles. The text of the book is English. Thirty-five subject headings remain open. No result here implies a general translation system or an empirical interpretation of the model.

## Reproduce the results

Use Python 3.10 or later with the standard library. Run at the top level of the extracted LanguageTree directory.

~~~sh
python3 -B examples/Example.py
python3 -B verify.py
~~~

The reading check verifies the listed file digests, the catalogue and proof references, the membership test and the worked example. If Node.js is installed it also checks the browser logic. For the complete run, put Lean 4.11.0 with Lake, Node.js 18 or later and a C11 compiler available as cc on the path.

~~~sh
python3 -B verify.py --full
~~~

The complete run builds the Lean project, compares all recorded axiom dependencies, checks 26 cases, runs the survey, and compares Python, JavaScript and C11 on 356,138 shortest ordered histories. A clean run may take several minutes. It retains a local Lake cache. See [Verification](VERIFICATION.md) for precise limits and the individual commands. All materials needed after installation are in this directory.

## Citation and reuse

Bauer, Daniel (2026). *The Language Tree. Recovering Words, Constructions and Routes.* English edition, version 1.0.0-rc.1. HRC-Q.

[CC BY-SA 4.0](LICENSE) · [Citation file](CITATION.cff) · [Source history](PROVENANCE.md) · [Contributing](CONTRIBUTING.md)
