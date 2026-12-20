# HRC-Q Brückengeometriesprache · Grundalgebra

**Alpha 0.1.0 · Vergleich 01 · Daniel Bauer · 20.12.2026**

Ein Rechenweg liegt als Bruchrechnung, als Zeichenfolge und als binäres Programm vor. Bleibt sein Wert erhalten? Der Satz `Formsprache.durchlauf` bejaht das für jeden Term der hier definierten rationalen Grundalgebra. Der Satz `Gesamt.gesamtvergleich` prüft zusätzlich die 39 Rechenwege dieser Ausgabe an einer separat geschriebenen Referenzliste.

## Einstieg

- **Deutsch** · Öffne [die Rechenprobe](Lesen/DE.html) oder die [drei Drucktafeln](HRC-Q_Brueckengeometriesprache_Alpha.pdf). Die Zeilen der Buchbeispiele lassen sich einzeln aufklappen.
- **English** · Open [the worked examples](Lesen/EN.html). Expand any of the 16 entries to see its input, notation, exact value and program bits.
- **Русский** · Откройте [примеры вычислений](Lesen/RU.html). В каждой из 16 строк можно посмотреть входные данные, запись, точное значение и двоичный код программы.
- **简体中文** · 打开[计算示例](Lesen/ZH.html)。展开 16 个示例中的任意一行，即可查看输入、符号表示、精确结果和程序的二进制编码。

Die vier Seiten sind offline lesbar. Für das Ausprobieren eigener Brüche benötigt der Browser JavaScript mit BigInt. Die deutsche Einzelausgabe `HRC-Q_Brueckengeometriesprache_Alpha_DE.html` kann separat weitergegeben werden. Die Nutzdaten stehen auch als UTF-8-Text in `Sprachtabelle.tsv`.

## Ein Aufruf für den gesamten Test

Im entpackten Projektordner mit Lean 4.11.0, Lake 5.0.0, Python ab 3.10 und Node.js ab 18 ausführen. Die Toolchain muss im Suchpfad verfügbar sein. Keine weiteren Lean-Pakete, Python-Module oder npm-Pakete erforderlich.

```sh
python3 Pruefen.py
```

Der Lauf prüft die Dateisummen, baut das Lean-Projekt, liest die Tabelle, prüft die Axiomabhängigkeiten und verwirft sechs gezielt beschädigte Tabellenkopien. Zusätzlich prüft er einen gekoppelten Fehler in Lean, die Zellkataloge in Python und den Rechner der vier HTML-Fassungen in Node.js. Die letzte Zeile eines erfolgreichen Laufs lautet `PASS_SCOPED`. Die protokollierte Ausgabe vor Erstellung der Prüfsummen steht in `Prueflauf.txt`. Beim Wiederholen kommen die beiden Prüfsummenmeldungen hinzu.

Für die reine Lean-Anwendung genügt ein einzelner Aufruf ohne Python und Node.js.

```sh
lake exe vergleich
```

Das Programm liest standardmäßig `Sprachtabelle.tsv`. Mit `lake exe vergleich Kopie.tsv` lässt sich gezielt eine geänderte Kopie gegen den kompilierten Stand prüfen. Das Programm meldet die erste fehlerhafte Kennung und beendet sich mit Fehlerstatus. Der strukturierte Text vergleicht Zahlen nach ihrem Wert. Gleichwertige Brüche dürfen daher beim Sollwert unterschiedlich gekürzt sein.

## K04 zum Nachrechnen

Bei der Eingabe **3/2** liefert die Gabel das Paar **(3/2, 3/2)**. Nach der Multiplikation steht **9/4**. Die zweite Gabel verbindet diesen Wert mit **2**. Die Differenz **9/4 − 8/4** beträgt **1/4**.

| Lesart | Ausführung | Wert |
|---|---|---|
| K04.a | `= = & × > 2 & − >` | 1/4 |
| K04.b · Horner | `1 = & × > 0 & + > = & × > 2 & − >` | 1/4 |
| K04.a · 25 Programmbits | `1101100100101100001100101` mit Eingabe 3/2 | 1/4 |

K04.c und K04.d führen dasselbe Programm wie K04.a mit 1 und 2 aus. Sie ergeben −1 und 2. Die Eingabe gehört also zum Rückweg. Der Binärcode hält die Befehle fest. Für die Textdarstellung muss zusätzlich bekannt sein, ob Platz 0 einen Einzelwert oder den ersten Wert eines Paars bezeichnet. Bei B02 und K10 ist die Zahl der ganzen Umläufe in der skalaren Rechnung fest eingesetzt. Der endliche Restklassenvergleich steht in `Vergleich.lean`. K12 prüft die drei Indizes der Werte 0, 1/2 und 1. Die Reste −2, 2 und 6 liefern keinen Treffer für 1/4.

Die gekoppelte Gegenprobe ersetzt in einer Kopie von K04.a sowohl das Verfahren als auch den Sollwert durch die Konstante 1/3. Der Tabellenvergleich gegen das eigene Ziel akzeptiert diesen Fehler. Die unabhängige Rechnung in `Gesamt.lean` erkennt ihn. Sechs weitere Proben verändern einzeln Sollwert, Operator, Bitfolge, Eingabe, Syntax oder Nenner.

## Reichweite und Register

| Bestandteil | Nachweis | Grenze |
|---|---|---|
| Grundalgebra, Schrift, Binärprogramm | `Algebra.lean`, `Schrift.lean`, `Binaer.lean`, `Formsprache.lean` | Rationale Konstanten, Variablen und vier Grundrechenarten. Die Division durch null bleibt gesperrt. |
| Zeichen und Paare | `Struktur.lean`, `Main.lean` | Laufzeittests für fünf Strukturzeichen und vier Rechenzeichen. Der allgemeine Satz gilt für die typisierte skalare Teilsprache. |
| Buchbezug | `Vergleich.lean`, `Sprachtabelle.lean`, `Gesamt.lean` | 16 ausgewählte Beispiele B01–B04 und K01–K12 mit 39 Teilrechnungen. 184 weitere Einträge stehen im Index. |
| Bezug und Form | `Projektion.lean`, `Lokal.lean` | Ganzzahlige Koordinaten, quadratische Maße, gemeinsame Verschiebungen, Sternfaktoren und umkehrbare Folgen lokaler Änderungen unter den angegebenen Bedingungen. |
| Kataloge | `Zelltest.py`, `Simplex.py`, `kontakt.py`, `raumsyntax.py` | Endliche Aufzählungen lokaler, unter Randbildung abgeschlossener Belegungen. Die leere Belegung zählt mit. |
| Historische Rollen | `Zeichen.csv`, `Kantenlogik.csv` | Elf Rollen, 121 geordnete Paare. 25 Folgen und 43 Gabeln passen nach ihren Typen. Die inhaltliche Übersetzung aller Rollen bleibt offen. |
| Lesefassungen | `Lesen.py`, `Lesetest.cjs` | Abgleich der Kennungen und Ergebnisfelder. 13.061 Rechnerfälle je Sprache mit nachgebildeten Bedienelementen. Die visuelle Darstellung im Browser und die Übersetzungsqualität sind keine Lean-Aussagen. |

Der aufgeschriebene K01-Vergleichswert ist ein exakter Bruch. Die Hardwarearithmetik wird nicht simuliert. In K05 sind die Koordinaten durch 6 geteilt. Die Rohfläche 104 ergibt 26/9. Zum regelmäßigen Zwölfeck mit Radius 1 bleibt −1/9. Diese Differenz gehört zum Formvergleich. Die Übersetzung desselben Rechenwegs liefert die Differenz null.

Für die 65 Belegungen eines Würfels mit allen zwölf Kanten ergeben sich 4.225 geordnete Nachbarpaare. Die Vereinigung liefert 2.113 unterscheidbare Ergebnisse. In 1.025 Fällen reicht sie für die Rücklese. Die übrigen 3.200 Paare benötigen zusätzlich die Herkunft der gemeinsamen Fläche. Mit Herkunftsangabe wurden alle 4.225 Paare rekonstruiert. Diese endliche Prüfung läuft separat in Python. Ein allgemeiner Vollständigkeitsbeweis für beliebige zusammengesetzte Körper bleibt offen.

## Reproduzierbarkeit

Alle 99 registrierten Lean-Sätze sind in `Satzregister.tsv` einzeln verzeichnet. 19 kommen ohne Axiome aus, darunter die 16 Referenzsätze. Sieben verwenden nur `propext`, 73 verwenden `propext` und `Quot.sound`. Der Prüfer gleicht die Namen und Abhängigkeiten ab. `sorryAx` und `Classical.choice` kommen in diesen 99 Nachweisen nicht vor.

`Tabellenquelle.py` vergleicht die beiden generierten Fassungen der Rechentabelle. `Lesen.py --check` baut die Lesefassungen im Speicher nach. Für eigene Erweiterungen in einer Arbeitskopie die Rechenwege, die unabhängig formulierten Referenzen und die Sprachtexte gemeinsam fortschreiben. Die Befehle `python3 Tabellenquelle.py --schreiben` und `python3 Lesen.py` erzeugen die geänderten Ausgaben. Für eine neue Ausgabe müssen auch Register, erwartete Testzahlen, Protokoll und Prüfsummen neu abgenommen werden.

**Grundlagen** · Daniel Bauer, Mathematische Formelsammlung, 12.12.2026. Der Index enthält alle 200 Titel und die Zeilen der deutschen Markdown-Fassung mit SHA-256 `91aa333dbe4631710fb1c8d5cb621580df312a3d829e0803207f46595fa9a065`. Die historischen Zeichen stammen aus Daniel Bauer, HRC/C12 · Die komplette Operatorenlogik, v1.1, 16.12.2026. Die Datei `HRC-Operatorenschrift.ttf` ist enthalten.

**Lizenz** · Daniel Bauer · [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). Die Ausgabe ist ein mathematischer Vergleich. Sie enthält keine empirische Prüfung.
