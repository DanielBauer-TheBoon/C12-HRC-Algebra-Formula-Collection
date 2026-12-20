"""Viersprachige HTML-Formentafel mit eingebetteten Vektorzeichnungen."""
from html import escape


# Dimension, Ecken, Kanten, Flächen, Volumenzellen, Belegungen, Rahmenklassen.
# Die Reihenfolge folgt den Zeichnungen. Kataloge: Zelltest und Simplex.
_ZAHLEN = (
    (1, 2, 1, 0, 0, 5, 4),
    (2, 3, 3, 1, 0, 19, 9),
    (2, 4, 4, 1, 0, 48, 15),
    (3, 4, 6, 4, 1, 167, 29),
    (3, 8, 12, 6, 1, 15936, 523),
)

_TEXTE = {
    "DE": (
        "Lokale Belegungen", "Fünf Grundformen im Vergleich",
        "Wer eine Zelle wählt, nimmt ihren ganzen Rand mit. Eine Kante braucht also beide "
        "Endpunkte. Belegungen, die durch eine Symmetrie der Form ineinander übergehen, "
        "gehören zur selben Rahmenklasse.",
        ("Form", "Dimension", "Ecken", "Kanten", "Flächen", "Volumenzellen", "Belegungen", "Rahmenklassen"),
        ("Strecke", "Dreieck", "Quadrat", "Tetraeder", "Würfel"),
        "Die leere Belegung zählt mit. Sind alle 12 Würfelkanten vorgegeben, bleiben "
        "<strong>65 Belegungen in 11 Rahmenklassen</strong>.",
    ),
    "EN": (
        "Local configurations", "Five basic shapes compared",
        "Selecting a cell includes its entire boundary. An edge therefore requires both "
        "endpoints. Configurations related by a symmetry of the shape belong to the same "
        "symmetry class.",
        ("Shape", "Dimension", "Vertices", "Edges", "Faces", "Volume cells", "Configurations", "Symmetry classes"),
        ("Line segment", "Triangle", "Square", "Tetrahedron", "Cube"),
        "The empty configuration counts. Requiring all 12 cube edges leaves "
        "<strong>65 configurations in 11 symmetry classes</strong>.",
    ),
    "RU": (
        "Локальные конфигурации", "Сравнение пяти основных фигур",
        "Вместе с каждой ячейкой выбирают всю её границу. Например, для ребра нужны обе его "
        "концевые вершины. Конфигурации, которые переходят друг в друга при симметрии фигуры, "
        "относятся к одному классу.",
        ("Фигура", "Размерность", "Вершины", "Рёбра", "Грани", "Объёмные ячейки", "Конфигурации", "Классы симметрии"),
        ("Отрезок", "Треугольник", "Квадрат", "Тетраэдр", "Куб"),
        "Пустая конфигурация тоже учитывается. Если заданы все 12 рёбер куба, остаётся "
        "<strong>65 конфигураций в 11 классах симметрии</strong>.",
    ),
    "ZH": (
        "局部构型", "五种基本图形的比较",
        "选取一个单元时，必须同时选取它的全部边界。例如，选取一条边就必须选取它的两个端点。"
        "通过图形自身的对称变换可以互相转换的构型属于同一对称类。",
        ("图形", "维数", "顶点数", "边数", "面数", "体单元数", "构型数", "对称类数"),
        ("线段", "三角形", "正方形", "四面体", "立方体"),
        "空构型也计入总数。若要求立方体的 12 条边全部保留，则剩下 <strong>65 种构型，分为 11 个对称类</strong>。",
    ),
}

# Jeweils Eckpunkte, sichtbare Kanten, verdeckte Kanten und getönte Flächen.
# Die Kanten verbinden die indizierten Eckpunkte ohne zusätzliche Hilfslinien.
_FORMEN = (
    (((11, 37), (89, 37)), ("01",), (), ()),
    (((50, 8), (18, 63.43), (82, 63.43)), ("01", "12", "20"), (), ("012",)),
    (((23, 10), (77, 10), (77, 64), (23, 64)),
     ("01", "12", "23", "30"), (), ("0123",)),
    (((50, 6), (12, 51), (47, 68), (88, 46)),
     ("01", "02", "03", "12", "23"), ("13",), ("012", "023")),
    (((47, 5), (81, 15), (54, 31), (20, 21),
      (47, 40), (81, 50), (54, 66), (20, 56)),
     ("01", "12", "23", "30", "15", "26", "37", "56", "67"),
     ("04", "45", "47"), ("0123", "1265", "2376")),
)


def _zeichnung(i):
    punkte, sichtbar, verdeckt, flaechen = _FORMEN[i]
    assert len(punkte) == _ZAHLEN[i][1]
    kanten = sichtbar + verdeckt
    assert len({frozenset(k) for k in kanten}) == len(kanten) == _ZAHLEN[i][2]

    def ort(j):
        x, y = punkte[int(j)]
        return f"{x},{y}"

    svg = ['<svg class="ft-bild" viewBox="0 0 100 74" aria-hidden="true" '
           'focusable="false" xmlns="http://www.w3.org/2000/svg">']
    for j, f in enumerate(flaechen):
        folge = " ".join(map(ort, f))
        svg.append(f'<polygon points="{folge}" fill="{("#e6f3ef", "#c5e1d9", "#f0f7f5")[j]}"/>')
    for klasse, gruppe in (("ft-fern", verdeckt), ("ft-nah", sichtbar)):
        if gruppe:
            pfad = " ".join(f"M{ort(a)} L{ort(b)}" for a, b in gruppe)
            svg.append(f'<path class="{klasse}" d="{pfad}"/>')
    for x, y in punkte:
        svg.append(f'<circle cx="{x}" cy="{y}" r="2.85"/>')
    return "".join(svg) + "</svg>"


_CSS = """
#formen{color:var(--ink,#172e37);font-variant-numeric:tabular-nums}
#formen .ft-marke{font:700 .77rem/1.45 Arial,sans-serif;letter-spacing:.105em;text-transform:uppercase;color:var(--accent,#006053);margin:0}
#formen .ft-text,#formen .ft-note{color:var(--muted,#475e64);font-size:.97rem;line-height:1.5;margin:.8rem 0}
#formen .ft-note strong{color:var(--ink,#172e37)}
#formen table{border-collapse:collapse;table-layout:auto;background:#fff;margin:1rem 0 0;width:100%;font-size:.94rem;line-height:1.35}
#formen th,#formen td{border:0;border-bottom:1px solid #b8cac6;background:transparent;color:inherit;padding:.45rem .6rem;font:inherit;letter-spacing:normal;text-align:right;text-transform:none;vertical-align:middle;overflow-wrap:normal}
#formen thead th{font-weight:bold;font-size:.81rem;background:#172e37;color:white;padding-block:.66rem}
#formen th:first-child{text-align:left}
#formen tbody tr:nth-child(even){background:#f3f7f5}
#formen tbody th{font-weight:600}
#formen tbody td:nth-last-child(-n+2){color:#005c50;font-weight:bold}
#formen td::before{content:none}
#formen .ft-form{display:flex;align-items:center;gap:.65rem}
#formen .ft-bild{display:block;width:4.7rem;height:3.48rem;flex:none}
#formen .ft-bild path{fill:none;stroke:#172e37;stroke-linecap:round;stroke-width:2}
#formen .ft-bild .ft-fern{stroke:#486762;stroke-width:1.65;stroke-dasharray:4 4}
#formen .ft-bild circle{fill:#006053;stroke:#fff;stroke-width:.7}
#formen .ft-label{display:none}
@media screen and (max-width:60rem){
 #formen table,#formen tbody{display:block;width:100%}
 #formen thead{position:absolute;width:1px;height:1px;overflow:hidden;clip-path:inset(50%)}
 #formen tbody tr{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));align-items:center;gap:.5rem 1rem;padding:.8rem;border:0;border-top:1px solid #b8cac6}
 #formen tbody th,#formen tbody td{display:block;width:auto;border:0;text-align:left;padding:0;overflow-wrap:anywhere}
 #formen .ft-form{flex-wrap:wrap;gap:.2rem .65rem}
 #formen .ft-label{display:block;font:400 .82rem/1.4 Arial,sans-serif;color:#475e64}
 #formen tbody td:nth-last-child(-n+2){border-top:1px solid #b8cac6;padding-top:.45rem}
}
@media print{
 #formen{break-inside:avoid}
 #formen .ft-text,#formen .ft-note{font-size:9.5pt;margin:6pt 0}
 #formen table{font-size:8.7pt;margin-top:8pt}
 #formen th,#formen td{padding:3pt 3.5pt}
 #formen thead th{background:white;color:#142930;font-size:7.7pt;border-block:1pt solid #142930;padding-block:4pt}
 #formen .ft-bild{width:37pt;height:27.38pt}
 #formen .ft-form{gap:4pt}
 #formen tr{break-inside:avoid}
}
"""


def abschnitt(lang):
    """Gib das eigenständig einfügbare Abschnittsfragment für DE, EN, RU oder ZH zurück."""
    lang = lang.upper()
    marke, titel, text, kopf, namen, note = _TEXTE[lang]
    html = [f'<section id="formen" lang="{lang.lower()}" aria-labelledby="ft-titel">',
            f'<style>{_CSS}</style>', f'<p class="ft-marke">{marke}</p>',
            f'<h2 id="ft-titel">{titel}</h2>', f'<p class="ft-text" id="ft-text">{text}</p>',
            '<table role="table" aria-labelledby="ft-titel" aria-describedby="ft-text ft-note">',
            '<thead role="rowgroup"><tr role="row">']
    html.extend(f'<th scope="col" role="columnheader">{escape(x)}</th>' for x in kopf)
    html.append('</tr></thead><tbody role="rowgroup">')
    for i, (name, werte) in enumerate(zip(namen, _ZAHLEN, strict=True)):
        html.append('<tr role="row"><th scope="row" role="rowheader">'
                    f'<span class="ft-form">{_zeichnung(i)}{escape(name)}</span></th>')
        for label, n in zip(kopf[1:], werte, strict=True):
            zahl = f"{n:,}".replace(",", {"DE": ".", "EN": ",", "RU": " ", "ZH": ","}[lang])
            html.append(f'<td role="cell"><span class="ft-label" aria-hidden="true">'
                        f'{escape(label)}</span>{zahl}</td>')
        html.append('</tr>')
    html.append(f'</tbody></table><p class="ft-note" id="ft-note">{note}</p></section>')
    return "\n".join(html)
