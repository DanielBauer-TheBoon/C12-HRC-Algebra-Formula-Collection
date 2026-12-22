# Sources and edition history

Daniel Bauer · The Language Tree · 22 December 2026

The English edition brings together an earlier teaching manuscript, two extensions about recoverability, and a cross-check of the Mathematical Formula Collection. The term order is fixed by HRCQ-015.1. The combined observation and history examples use HRCQ-015.1+016.1. Those are data-format versions. The edition number 1.0.0-rc.1 identifies this book and companion.

| Source group | Included material | Where to inspect it |
|---|---|---|
| HRC-Q 015 | 185 nonzero D4 terms, six history modes, ten writing templates | [Term list](proofs/Trace.lean) and [programs](examples/Anwendung/) |
| HRC-Q 016 | 24 readers, 48 methods, 72 binary class columns | [Survey](survey/README.md) |
| HRC-Q 017 | Protected history rank and nested return conditions | [Side](proofs/Side.lean) and [examples](examples/README.md) |
| Worked example and additions | Four constructions, controlled sentences, three joint returns and shifted phases | [RoundTrip](proofs/RoundTrip.lean), [JointReturn](proofs/JointReturn.lean), [PhaseCheck](proofs/PhaseCheck.lean) |
| Mathematical Formula Collection, 12 December 2026 | Earlier 86 Werk and 200 Tafel entries, 200 replays, proofs of equivalence | [Catalogue](catalogue/README.md) and [Statements](proofs/Statements.lean) |
| Recovery of arbitrary words | Direct upper bound and matching lower bounds for the stated readers | [Joint](proofs/Joint.lean) and [measurements](lab/README.md) |

The catalogue retains the author’s earlier English mathematical examples and source bibliography. It supplies qualifications next to the relevant entries. The bibliography has been carried over. Following a reference requires network access. The reported tests concern the accompanying computations and formal propositions.

The 57 historical source modules in proofs/Kern reproduce their earlier contents. The companion reorganizes the selected sources into one Lake project, separates the exercises from their test programs and supplies a common index. Raw working archives and build products are omitted. The component proved in a given case is determined by the actual Lean statement. The distinction between a proof and a finite case evaluation matters throughout.

© 2026 Daniel Bauer. The original book and accompanying material are offered under [Creative Commons Attribution-ShareAlike 4.0 International](LICENSE). The external works cited in the catalogue retain their own terms. AI tools assisted with editing, programming and checks. The author is Daniel Bauer.
