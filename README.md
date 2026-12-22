# C12-HRC-Algebra-Formula-Collection

## The Language Tree

**Recovering Words, Constructions and Routes** · Daniel Bauer · English edition 1.0.0-rc.1

Four ordered pairs give the same result. Can three observations and a damaged message recover the original pair? Follow 0330 ⊕ 000F = 033F from a diagram on paper to a checked Lean proof. Then change the starting phase and see why recovering the word can still leave its route open.

[Zenodo · DOI 10.5281/zenodo.25511273](https://doi.org/10.5281/zenodo.25511273) · [Download the complete edition](Downloads/LanguageTree/1.0.0-rc.1/The_Language_Tree_1.0.0-rc.1.zip) · [SHA-256](Downloads/LanguageTree/1.0.0-rc.1/SHA256SUMS.txt)

[Read the 44-page book](LanguageTree/book/The_Language_Tree.pdf) · [Plain text](LanguageTree/book/The_Language_Tree.txt) · [Examples and instructions](LanguageTree/) · [Mathematical catalogue](LanguageTree/catalogue/) · [Lean register](LanguageTree/proofs/Register.csv)

The companion includes three interactive exercises, 200 formula examples and tests of all 1,152 reader–method pairs. Extract the ZIP and open **LanguageTree/index.html** locally. The book is in English. All 200 formula titles are indexed in English, German, Russian and Chinese. The existing formula collection and bridge geometry editions remain available below.

## HRC-Q Brückengeometriesprache · V2 · 0.2.0-alpha

[Start and examples](Brueckengeometriesprache/V2/) · [Complete PDF](Brueckengeometriesprache/V2/HRC-Q_Brueckengeometriesprache_V2.pdf) · [Cube appendix](Brueckengeometriesprache/V2/HRC-Q_V2_Anhang_Wuerfel.pdf) · [Step-by-step text](Brueckengeometriesprache/V2/Endlauf.txt)

[Python adapter and installation](Brueckengeometriesprache/Python/) · [Worked example](Brueckengeometriesprache/Python/beispiel.py) · [Contribute](CONTRIBUTING.md) · [Report an issue](https://github.com/DanielBauer-TheBoon/C12-HRC-Algebra-Formula-Collection/issues/new)

The adapter joins finite forms on their shared axes. The two residual lists preserve unmatched cells for exact recovery. Python 3.10 or later is sufficient to run the example. [Earlier release and provenance](https://doi.org/10.5281/zenodo.25453441).

[Zenodo · V2 · 0.2.0-alpha](https://doi.org/10.5281/zenodo.25454309) · [Cube decomposition and address checks](https://github.com/DanielBauer-TheBoon/C12-HRC-Algebra-Formula-Collection/blob/09546f4fa2551d205a359e93d47b38be193a17cb/Brueckengeometriesprache/V2/HRC-Q_V2_Anhang_Wuerfel.pdf)

### What the data check can detect

The Python adapter compares the returned cell sets and residual lists with the inputs supplied for verification. Reordering the same cells passes. In a separate test, changing one returned address from (0, 0, 0) to (0, 0, 4) failed the check. The adapter does not observe the transmission channel or identify where a discrepancy arose.

**Messgrenze.** Der Takt ordnet die Modellschritte. Für den Datenvergleich zählt, ob sich die geprüften Angaben gegenüber der Referenz ändern. Bleiben die geprüften Werte gleich, lässt sich an ihnen keine Störung ablesen. Ein abweichendes Ergebnis allein belegt weder einen Kanalfehler noch einen Eingriff.

[Technical note 01 · Rotationsbrücke und sichtbares Aufbausignal · Lean 4](Brueckengeometriesprache/HRCQ_TN01.lean)

### Quadral view · C12-Linse

[Open the offline example](Brueckengeometriesprache/V2/Start.html) by downloading the HTML file and expanding **Optionale Ansicht · Quadraltafel**. The four readings share a single 4 × 4 input. In the example, the sum is 26/9 and the three contrasts are −8/9, 0 and −4/9. Two different inputs produce the same readings. Keep the original cells or the reconstruction data if later operations need individual values.

Die **Innenansicht** ist die optionale C12-Linse. Sie zeigt Summe und drei Vergleiche derselben Tafel. „Closed to user“ bezeichnet hier einen möglichen Einsatz in einer zugangsbeschränkten Anwendung. Zugriffsrechte und eine gegebenenfalls benötigte Verschlüsselung liegen bei der einbindenden Anwendung. Der veröffentlichte Adapter enthält beides nicht.

This view provides neither encryption nor access control. A host application that needs either must supply it separately.

## Mathematical Formula Collection

The Mathematical Formula Collection  contrasts classical mathematics with finite rational computation in the HRC/C12 system across 62 print pages. 200 addressable entries present the problem statement, the classical derivation, the HRC/C12 calculation on the same example, the named comparison quantity, and a classical reference. An alphabetical formula index covers all four parts, and the complete Markdown edition permits reuse under CC BY-SA 4.0.

Geometry spans planar and spatial basic forms, conic sections, spherical segments, and all five Platonic solids. Additional sections cover trigonometry, analytic geometry, differential and integral calculus, linear algebra, series, number theory, logic, and stochastics. Five foundational questions are examined using finite model problems. Part IV works through all 36 original structural riddles; for instance, the dodecagon of the sixth-grid yields the exact area 26/9, whose difference from the unit circle decomposes cleanly into the chord component 3 − π and the grid component −1/9.

The verification package documents the technical source state B1–6b (6b.028-r1), the three source lists, and the full Lean/Lake run. Lean 4.11.0 verified 86 core declarations and 200 additional finite computational checks without sorryAx or Classical.choice. Examples, general theorems, and continuum statements are assigned to their respective domains of validity, and model calculations on open foundational questions refer to the finite systems described.

 

<details>
<summary>Archive · Brückengeometriesprache Alpha 0.1.0</summary>

[HRC-Q Brückengeometriesprache · Alpha 0.1.0](Brueckengeometriesprache/) · [ZIP](Brueckengeometriesprache/HRC-Q_Brueckengeometriesprache_Alpha_0.1.0.zip)

</details>
