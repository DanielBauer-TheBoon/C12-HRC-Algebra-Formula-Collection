# HRC-Q · Python adapter

Daniel Bauer · 20.12.2026 · V2 · 0.2.0a1 · [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/)

Connect two finite geometric forms through matching coordinates and return the unmatched cells separately. The example runs locally with Python 3.10 or later. No account, external service, runtime dependency or change to the host engine is required to try it.

## Try it locally

Run these commands from this directory. The source folder works without installation.

```sh
python3 beispiel.py
python3 test_bruecke.py
```

The example links an edge in XY with a square in XZ. Expect 9 matches, 0 remaining cells on the left and 6 on the right. Both inputs are recovered. For installation into another Python project, use a virtual environment and the wheel from this directory.

```sh
python3 -m pip install --no-index --no-deps ./hrcq-0.2.0a1-py3-none-any.whl
```

```python
from hrcq import kreuz, pruefe, zurueck

a = {"achsen": "XY", "einheit": "u", "rahmen": "O", "zellen": [[0, 0]]}
b = {"achsen": "XZ", "einheit": "u", "rahmen": "O", "zellen": [[0, 2], [2, 2]]}
v = kreuz(a, b)
assert v["zellen"] == [[0, 0, 2]]
assert v["rest_b"] == [[2, 2]]
assert pruefe(a, b, v)
assert zurueck(v) == (a, b)
```

## Input contract

Each record has exactly four fields. The host provides all coordinate transforms before calling the adapter. Matching labels alone cannot establish real alignment.

| Field | Contract |
|---|---|
| `achsen` | Ordered nonempty subset of XYZ, without repeats. At least one axis must be shared. |
| `einheit` | Same nonempty unit identifier on both sides. |
| `rahmen` | Same nonempty frame identifier including origin, axis direction and scale. |
| `zellen` | List of distinct integer tuples represented as JSON arrays, one component per axis, from 0 to 30. Even entries denote vertices and odd entries open intervals. The two boundary coordinates of each interval must also occur. The empty list is valid. |

`kreuz` joins on every common axis. The first object sets the output order, followed by new axes from the second. The JSON result has `a` and `b` for the two axis orders, `achsen`, `einheit`, `rahmen`, `zellen`, `rest_a` and `rest_b`. Lists are sorted canonically. Recovery preserves the sets of addresses, independently of input sorting. Keep both residual lists. Dropping cells with no partner can make recovery ambiguous.

`pruefe` compares the result with a separate enumeration of target addresses and checks recovery. It returns False for inconsistent results. Invalid inputs raise ValueError. `zurueck` reconstructs and checks both forms. The check is mathematical and carries no authentication guarantee. `vergleiche("6/8","3/4")` compares rational numbers by cross multiplication. `wuerfel(16).schale` returns 1352 for 16 cells on each side.

## Auf Deutsch

Die Funktion `kreuz` bindet über alle gemeinsamen Achsen. Sie setzt einen einheitlichen, bereits ausgerichteten Rahmen voraus. Die zwei Restlisten bleiben für den Rückweg erhalten. `pruefe` zählt die möglichen Zieladressen unabhängig ab. `zurueck` liest beide Formen als Mengen von Adressen zurück. Einheiten, Skalierung und fachliche Deutung verantwortet das aufrufende System. Der Adapter dient dem geometrischen Modellvergleich. Eine physikalische Gültigkeit ist nicht geprüft.

## Contribute

[Report a reproducible example](https://github.com/DanielBauer-TheBoon/C12-HRC-Algebra-Formula-Collection/issues/new) or fork the formula collection, add a small failing example to `test_bruecke.py`, implement the change and open a pull request. Include input, expected result, observed result and Python version. Use synthetic data. Keep the two residual lists and the old examples testable.

[Main source and proofs](https://github.com/DanielBauer-TheBoon/C12-HRC-Algebra-Formula-Collection/tree/main/Brueckengeometriesprache/V2) · [Earlier citable version](https://doi.org/10.5281/zenodo.25453441)
