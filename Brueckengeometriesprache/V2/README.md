# HRC-Q Brückengeometriesprache · V2

Daniel Bauer · Alpha 0.2.0 · 20.12.2026 · [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/)

[Gesamtfassung](HRC-Q_Brueckengeometriesprache_V2.pdf) · [Anhang W – Würfelzerlegung](HRC-Q_V2_Anhang_Wuerfel.pdf) · [Endlauf in Worten](Endlauf.txt)

## Einstieg

[Start.html](Start.html) herunterladen und im Browser öffnen. Zwei Quadrate mit gemeinsamer X-Achse lassen sich verbinden und wieder trennen. Die Würfelprobe wechselt zwischen 16 Zellen und 16 Knoten je Seite. Die Quadraltafel ist eine optionale Ansicht. [Umlauf.html](Umlauf.html) prüft den vollständigen Umlauf an einer markierten Ecke.

Für den Textmodus reicht Python ab 3.10 ohne Zusatzmodule. Im entpackten Verzeichnis ausführen.

```sh
python3 formsprache.py 'trennen(binden(A,B))'
python3 formsprache.py 'zweite(A,zaehlen(A,A))'
python3 formsprache.py 'schale(wuerfel(16))'
python3 formsprache.py 'raum(16,linear(16,punkt(9,8,7)))'
python3 Verlauf.py 16
```

Der erste Aufruf stellt die beiden Ausgangsquadrate wieder her. Der zweite liefert das erste Quadrat. Die weiteren Beispiele ergeben 1.352 Schalenzellen, die Adresse (9, 8, 7) und die vollständige Schalenfolge.

## Was wird verbunden?

A bestimmt den Rahmen. Die Koordinaten gleich benannter Achsen müssen schon vor der Berechnung in Lage, Richtung und Maßstab übereinstimmen. Jede Form enthält den gesamten Rand ihrer Zellen. In der Python-Schnittstelle bezeichnen 0, 1, 2 den Anfang, das offene Intervall und das Ende der ersten Einheitsstrecke. Die Lesetafel schreibt dafür 0, Stern und 1. Das 16-Knoten-Raster stellt je Achse 31 solcher Adressen bereit. Die reine Zählung mit `wuerfel(n)` ist unabhängig von dieser Adressgrenze.

| Ausdruck | Ergebnis | Bedingung für den Rückweg |
|---|---|---|
| `binden(A,B)` | Treffer und zwei getrennte Reste | `trennen` rekonstruiert beide Seiten einschließlich ihrer Achsenfolge. |
| `form(binden(A,B))` | Nur die Treffer | Beide Projektionen genügen bei gleicher Belegung der gemeinsamen Adressen. |
| `produkt(A,B)` | Alle Kombinationen getrennter Achsen | Auch bei einer leeren Seite bleiben die nicht zugeordneten Stellen im Verbund. |
| `zaehlen(A,B)` | Stellen mit einfacher und doppelter Belegung | `zweite(A,zaehlen(A,B))` liefert B im gleichen Rahmen. |
| `vereinigen(A,B)`, `schnitt(A,B)` | Gesamtform bzw. gemeinsamer Teil | Beide zusammen und A genügen. Einzeln können sie Information verlieren. |
| `wechsel(A,B)` | Wechsel an der Adresse B | Ungültige Änderungen bleiben gesperrt. |
| `plus`, `minus`, `mal`, `teilen` | Exakte Bruchrechnung | Division durch null bleibt gesperrt. |
| `wuerfel(n)` | Zerlegung eines vollen Würfels | `anzahl`, `kern`, `schale` und `aussen` lesen die Zählwerte. |
| `linear(n,punkt(x,y,z))`, `raum(n,j)` | Wechsel zwischen Ort und linearer Adresse | n positiv, nullbasierte Indizes unter n je Achse bzw. unter n³ in der Liste. |

## Eigene Belegungen

```python
from formsprache import Form, lauf, wort
a = Form.aus('XY', (0, 1))
b = Form.aus('XZ', (1, 1))
v = lauf(wort('binden(A,B)'), (a, b))
assert (len(v.form.zellen), len(v.rechts)) == (9, 6)
assert lauf('trennen(E)', v) == (a, b)
```

`Form.aus` ergänzt erforderliche Ränder. Der reguläre Konstruktor `Form` lehnt unvollständige Eingaben ab. A und B lesen die beiden Teile, E die ganze Eingabe. `paar`, `links` und `rechts` setzen Ausdrücke zusammen. Das Programmwort enthält die Rechnung. Die Eingabe wird separat übergeben.

## Nachweise und Grenzen

`python3 Pruefen.py` führt alle Prüfungen aus. Der vollständige Lauf benötigt zusätzlich Lean 4.11.0, Lake 5 und Node.js ab 18. Er entpackt die unveränderte Grundalgebra in einen temporären Ordner und prüft die V2-Module darauf. [Prüflauf](Prueflauf.txt) und [Dateiprüfsummen](SHA256SUMS.txt) liegen bei. Die Zahlen zum Prüfumfang beziehen sich auf abgefragte Sätze und Testfälle.

- 99 Lean-Belege der Grundalgebra und 109 weitere Belege. Die 109 enthalten 9 zum Verbund, 7 zur Würfelzerlegung und 5 zur Adressumrechnung.
- [Verbund.lean](Pruefung/Verbund.lean) beweist die Rücklese unter der Voraussetzung, dass Partner an belegten Adressen entscheidbar sind. Für die verwendeten endlichen Mengen ist das durch Suche möglich.
- [Wuerfelzahl.lean](Pruefung/Wuerfelzahl.lean) und [Adresse.lean](Pruefung/Adresse.lean) führen Zählung und Indexumkehr allgemein. [Die Gegenrechnung](pruefe_wuerfel.py) zählt separat aus.
- Die neue Laufzeit und ihr Format HQ2 sind durch Rechenproben geprüft. Der formale Satz über die ursprüngliche Grundalgebra deckt den neuen Python-Interpreter und das neue Byteformat nicht vollständig ab.
- Die 39 Rechenwege aus 16 Einträgen wurden abgeglichen. Die übrigen 184 Buchpositionen sind indexiert. Die allgemeine Übertragung bleibt offen. Die elf historischen Rollen haben ein Typregister. Ihre vollständige Ausführung bleibt ebenfalls offen. Keine empirische Prüfung.

[Grundalgebra 0.1.0](https://doi.org/10.5281/zenodo.25453441) · [Erste GitHub-Fassung](https://github.com/DanielBauer-TheBoon/C12-HRC-Algebra-Formula-Collection/tree/2181b76d6bd2d4d2d01fd33613792162314fbe86/Brueckengeometriesprache)
