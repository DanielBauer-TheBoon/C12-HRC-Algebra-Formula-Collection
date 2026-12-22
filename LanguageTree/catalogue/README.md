# Reference catalogue

Daniel Bauer · The Language Tree · 1.0.0-rc.1 · CC BY-SA 4.0

Open [index.html](index.html) after downloading the files. The interactive page uses local data, JavaScript and native MathML. No server, network connection or font download is needed. The references inside a worked example point to outside publications. Opening those links requires a connection.

Try entering `M09` in the search field. You will find two records. [TREE1/M09](index.html#TREE1/M09) describes downward closure. [LK1/M09](index.html#LK1/M09) studies a characteristic polynomial. Use the complete, case-sensitive address in programs. The search interface accepts partial names and ignores case.

## The four collections

| Prefix | Records | Contents |
|---|---:|---|
| TREE1 | 123 | One root, five branches, 25 families, 24 readers, 48 methods, six ways to retain history, ten templates, three programs and one interchange format |
| LK1 | 200 | Forty geometry examples, 119 secondary mathematics examples, five foundational questions and 36 structural problems |
| CASE1 | 26 | Tests of the possible words, constructions and routes after applying all constraints |
| FIELD8 | 63 | A subject index with links to methods and worked examples. Thirty-five subjects have no links yet |

Among the 412 records, 52 local names occur twice. The tree and formula collections share 40 names. The formula and test collections share 12. The two records in each pair have independent meanings.

## Reading the examples

The 200 examples in the HTML use the English text of Daniel Bauer’s *Mathematical Formula Collection* dated 12 December 2026. Headings have been standardised and mathematical notation has been typeset for the web. The supplied titles in English, German, Russian and Chinese share stable identifiers. They serve as lookup aids. The English worked text has no parallel translation in this catalogue.

Check the reading note before using an example. In [LK1/R09.01](index.html#LK1/R09.01), the signed remainder is the limit minus the partial sum, giving −1/12. The finite comparison tests the reverse subtraction, giving +1/12. Both subtraction orders appear in `Signed.signedRemainder`. A successful comparison concerns precisely the proposition shown. It does not settle a broader conjecture, validate every textbook statement or certify a translation. The source bibliography has been carried over as supplied.

Subject and test headings in English are editorial guides to the German entries. The questions under FIELD8 remain in the original German. The 272 links from subjects to formula records are editorial associations. Each link points both ways. A subject can also have method links. The ten named writing templates use a fixed vocabulary. The program and format records refer to the capabilities listed in inventory 015.

## Data dictionary

Both CSV files use UTF-8, commas and a header row. Read addresses as text, preserving leading zeros. Empty cells indicate that a field does not apply or that no association was recorded.

### [addresses.csv](addresses.csv)

| Columns | Meaning |
|---|---|
| address, kind | Primary key and record type |
| en, de, ru, zh | Display titles. Russian and Chinese appear for formula records only. Some template names use their own script |
| parent | Immediate TREE1 ancestor. The root has no parent |
| same_id | Different record with the same local name |
| links | Space-separated full addresses of associated subjects, examples or methods |
| description, note | Observation, category, test explanation or source question, followed by any qualifications |
| classes_1, classes_6 | Counts of distinct outputs from one observation and from six aligned observations of the same method. Reader records give the initial reduced count only |
| werk | Space-separated names of earlier results for the 68 entries with historical counterparts |
| tafel, replay, comparison | Original test, independent finite calculation and equivalence lemma. Look up their declaration names in [Register.csv](../proofs/Register.csv) |
| proposition | Exact finite claim from [Replay.lean](../proofs/Replay.lean). The four-argument predicate E checks positive denominators and equality by cross multiplication |
| words, constructions, routes, triples | Distinct projections and total number of compatible triples. Counts need not multiply because the choices can depend on one another |
| first_conflict | First failed condition, or none |

### [pairs.csv](pairs.csv)

Each of the 24 readers is paired with all 48 methods. The key consists of `reader` and `method`. The two six-phase rows undergo the same rotation. The three prefixes specify the available orientation information.

| Prefix | Convention |
|---|---|
| aligned | The common start is known |
| station | With a calibrated start and one phase step per station change, the final station among four leaves offsets 0, 2 and 4 after parity alignment |
| unknown | All six common offsets are possible |

For each prefix, `classes` counts distinct profiles, `unique` counts singleton profiles, `peak` is the maximum number of words with one profile, and `bits` is the least nonnegative integer b such that 2ᵇ is at least the peak. These bits distinguish candidate words. They do not encode the ordering of a construction or its historical route.

## Checks

From this directory, run the following commands with Python 3 and Node.js.

    python3 check.py
    node test.js

The Python check compares the embedded records with both CSVs, validates addresses and links, matches 686 declaration names against the adjacent Lean register and compares the 200 quoted propositions with the source. It accepts a different proofs directory as its first argument. The Node test exercises every record, every pair view and selected controls with a simulated document. It checks generated content and navigation. Browser rendering and mathematical proof checking are separate tasks.
