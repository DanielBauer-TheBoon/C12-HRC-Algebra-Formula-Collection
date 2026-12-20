# Contributing to the HRC-Q Python example

Daniel Bauer · CC BY-SA 4.0

## Without a code change

[Open an issue](https://github.com/DanielBauer-TheBoon/C12-HRC-Algebra-Formula-Collection/issues/new). German or English is welcome. Include the version, a minimal synthetic input, what you expected and the actual result. Remove personal data and secrets. A GitHub account is sufficient for a report.

## With a code change

1. Fork the repository, create a branch and open [the example](Brueckengeometriesprache/Python/beispiel.py).
2. In `Brueckengeometriesprache/Python/`, run `python3 beispiel.py` and `python3 test_bruecke.py` with Python 3.10 or later.
3. Add a small regression test. Keep units, axis ordering and unmatched cells explicit. Explain any intentional format change.
4. Open a pull request back to this repository with a short rationale and the results. Changes are reviewed before integration. No direct write access to the project or private storage is needed.

For shared changes to the interpreter, use the [formula collection](https://github.com/DanielBauer-TheBoon/C12-HRC-Algebra-Formula-Collection/tree/main/Brueckengeometriesprache/V2) as the reference implementation. The example is a versioned copy. Please identify the version when reporting a difference.

## Mitarbeit auf Deutsch

Ein reproduzierbares Beispiel genügt für eine Fehlermeldung. Für einen Änderungsvorschlag das Repository forken, den Fehler mit einem Test belegen, beide Prüfungen ausführen und einen Pull Request öffnen. Bitte nur frei teilbare Testdaten verwenden.
