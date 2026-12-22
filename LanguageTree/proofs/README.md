# Lean proofs for The Language Tree

Daniel Bauer · 1.0.0-rc.1 · CC BY-SA 4.0

Start with [RoundTrip.lean](RoundTrip.lean) for the calculation in the book or [Joint.lean](Joint.lean) for the result on all 65,536 words. [Register.csv](Register.csv) gives a file, line and axiom list for each of the 1,300 selected declarations. The project includes their Lean dependencies. All source files use UTF-8.

## Check the edition

Install Lean 4.11.0 with its matching Lake and place Lake on your path. The file [lean-toolchain](lean-toolchain) pins the version. The project has no external Lean packages. Once the toolchain is installed the checks can run offline.

From this directory, the following command checks the register, builds in a temporary directory, compares the axiom dependencies returned by Lean for every listed name and checks the answers of 26 examples. It uses Python 3.10 or later with the standard library. The fresh build may take several minutes.

~~~sh
python3 check.py
~~~

For incremental work, run `python3 check.py --reuse` to keep a local Lake cache. The older imported modules may emit linter warnings about unused variables and simplifications. To inspect the unfiltered Lean output directly, run these commands from this directory.

~~~sh
lake build
lake env lean Audit.lean
lake env lean --run RunExamples.lean
~~~

The last command checks a list of example rows in Lean. It evaluates a finite program. The formal statements are checked by the build and listed separately in [Audit.lean](Audit.lean). To inspect a statement after building, put the following lines in a file named `Inspect.lean` here and run `lake env lean Inspect.lean`.

~~~lean
import RoundTrip
import Joint
import JointReturn
#check RoundTrip.complete
#check Joint.both
#check JointReturn.reliable
#print axioms Joint.both
~~~

## Four ways into the proofs

### 1. Read the book example backwards

[Observation.lean](Observation.lean) defines the two readers, their twelve labelled slots and one simultaneous update. `Observation.threeSuffice` uses slots 0, 8 and 11. They are S00 at phase 0 and M09 at phases 2 and 5. `Observation.atLeastThree` establishes the minimum for isolating the particular word `033F`. [Trace.lean](Trace.lean) assigns ranks to four ordered constructions. [Side.lean](Side.lean) describes a protected encoding of the construction rank.

`RoundTrip.complete` concerns the admissible pairs for that example and a specified reception condition. The parser accepts four exact English sentences and four exact German sentences. `RoundTrip.backTranslation` is a result about these controlled strings. It makes no claim about arbitrary natural language.

### 2. Change the question to all words

[Joint.lean](Joint.lean) proves `Joint.both` for a known common start on the open 4 × 2 × 2 block with intact measurements. Given at most two selector bits and a fixed selection of S00 and M09 slots, at least six slots are needed. A consecutive prefix must contain at least four phases. One decoder meets both bounds simultaneously. [Prefix.lean](Prefix.lean) and [SixMinimum.lean](SixMinimum.lean) prove the separate lower bounds.

`Joint.six` retains full readings in the source definition. The decoder in `Joint.read` reorders the slots and uses `Window.trim` to keep just the low four bits of each M09 value. It uses S00 at phases 2 and 3 and M09 at phases 0 through 3. The selector comes from the state at phase 2. In [Window.lean](Window.lean) the other six-slot schedule uses an initial-state selector. The values for the same word can differ.

| Quantity for 033F | Binary value | Reference |
|---|---|---|
| Rank of the ordered pair 0330, 000F in the book | 01 | [RoundTrip.printed](RoundTrip.lean) |
| Selector for the initial state | 11 | [Joint.originalExample](Joint.lean) |
| Selector for the state after two updates | 10 | [Joint.originalExample](Joint.lean) |

Both selector values concern word recovery. The rank concerns a particular construction. A changed selector can choose a different valid word, as [Seven.changedTag](Seven.lean) shows. The six-slot result minimizes the number of fixed observations and the necessary prefix. Its widths after trimming total 50 bits with the selector, compared with 16 bits for storing the word itself.

### 3. Test the assumptions behind a successful return

[PhaseCheck.noReader](PhaseCheck.lean) exhibits the effect of rotating both complete rows by two positions. A common shift can turn `033F` into the readings of `3F0C` without changing the construction rank. [Fibres.lean](Fibres.lean) supplies lower bounds for the three allowed sets of offsets. [Closure.lean](Closure.lean) takes an aligned class bound as a hypothesis. [Adaptive.covered](Adaptive.lean) discharges that hypothesis within Lean. `Adaptive.exactWidths` establishes widths 2, 4 and 5 for the full rows with a fixed start, even offsets or unrestricted common offsets respectively.

[ReturnCore.lean](ReturnCore.lean) classifies projections of a common set of surviving triples. Each triple records the word, construction and route. [JointReturn.exactlySeven](JointReturn.lean) identifies the seven possible status triples when each construction determines its word. `JointReturn.reliable` requires that the actual row survive. [RouteEvidence.lean](RouteEvidence.lean) explains why an unverified declaration by itself cannot establish a history.

### 4. Follow a formula across the table

Take the address `LK1/G01.01`. Find `Tafel.G01_01` in [Tafelproben.lean](Tafelproben.lean), `Replay.G01_01` in [Replay.lean](Replay.lean) and `Statement.G01_01` in [Statements.lean](Statements.lean). The last declaration relates the **types** of the two finite tests. [Bridge.lean](Bridge.lean) explains the cross products and signed conversions. `Bridge.truncation` illustrates why changing the type of a subtraction requires a check.

All 200 formula triples can be found with the same naming rule. A finite calculation has the scope of its proposition. A general formula or a physical interpretation would need separate evidence. `Registry.m09` in [Registry.lean](Registry.lean) illustrates why the register prefix belongs to the address.

## How to count the results

| Register group | Named declarations |
|---|---:|
| Prerequisite | 22 |
| 015, 016 and 017 | 68 + 62 + 116 |
| Worked example and further readings | 60 + 22 |
| Three returns and phase | 68 + 8 |
| Replay and other appendix proofs | 200 + 72 |
| Bounds and decoders | 107 |
| Werk and Tafel | 86 + 200 |
| Bridge and Statement | 9 + 200 |
| **Distinct registered names** | **1,300** |

The register counts selected declarations once by fully qualified name. It includes earlier work, worked cases, auxiliary lemmas and equivalences. The number excludes many imported lemmas and the 26 executable examples. Lean reports 632 names without axiom dependencies, 145 with `propext` alone, four with `Quot.sound` alone and 519 with both. No listed result depends on `sorryAx` or `Classical.choice`. These statements concern Lean proofs. Python, browser behaviour, translations and empirical claims have separate validation requirements.

## Source note

The common dependencies in [Kern](Kern) and [Formelwerk](Formelwerk) are retained from Daniel Bauer’s HRC/C12 formula collection, edition 1.0, under CC BY-SA 4.0. This edition unifies the Lake configuration, consolidates identical modules, moves diagnostic commands into a single audit and clarifies the description of the bound in `Closure.lean`. The mathematical declarations retain their names and proofs. See the [licence](../LICENSE).
