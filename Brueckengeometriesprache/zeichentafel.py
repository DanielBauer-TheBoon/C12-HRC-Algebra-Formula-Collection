"""Mehrsprachige Zeichentafel. Aufruf: python3 zeichentafel.py DE"""
import base64
import csv
import hashlib
from html import escape
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parent
FONT_SHA256 = "eaa8942c6f5cc86e46478a93ab1f59854c5f32c5a4b497b9f31d5510466bba4a"
ROLLEN = tuple("DCSILFUEKRZ")
STRUKTUR = ("=", "&", ">", "<1", "<2")
RECHNEN = ("+", "−", "×", "÷")
BEISPIELE = {
    "=": ("=", "3/2"),
    "&": ("= 2 &", "(3/2, 2)"),
    ">": ("= = & × >", "9/4"),
    "<1": ("= 2 & <1 >", "3/2"),
    "<2": ("= 2 & <2 >", "2"),
    "+": ("= 2 & + >", "7/2"),
    "−": ("= 2 & − >", "−1/2"),
    "×": ("= 2 & × >", "3"),
    "÷": ("= 2 & ÷ >", "3/4"),
}

TEXTE = {
    "DE": dict(
        titel="Zeichen und Leseregeln",
        start="Alle Beispiele beginnen mit 3/2. Die Zahl 2 steht für den festen Wert zwei. Der Pfeil zeigt das Ergebnis.",
        struktur="Fünf Strukturzeichen", rechnen="Vier Rechenarten mit Brüchen",
        index="Elf Operatorrollen", typ="Eingabe → Ausgabe",
        status="Die Rollen gehören zum Vokabular der Operatorenlogik v1.1. Die Typen zeigen, welche Werte jede Rolle annimmt und zurückgibt. Ihre Verwendung in HRC-Q wird einzeln geprüft.",
        regel=["Die Eingabe unverändert übernehmen.", "Beide Zweige mit derselben Eingabe auswerten und die Ergebnisse paaren.",
               "Das erste Ergebnis an den zweiten Schritt übergeben.", "Den ersten Wert des Paars lesen.", "Den zweiten Wert des Paars lesen."],
        namen=["Addition", "Subtraktion", "Multiplikation", "Division"],
        sperre="Der zweite Wert muss bei der Division von null verschieden sein.",
        sprache=["zwei", "ergibt", "drei Halbe", "das Paar aus drei Halben und zwei", "neun Viertel", "sieben Halbe", "minus ein Halb", "drei", "drei Viertel"],
        schrift="Schrift", typen={},
    ),
    "EN": dict(
        titel="Symbols and how to read them",
        start="Each example starts with 3/2. The numeral 2 denotes the constant two. The arrow points to the result.",
        struktur="Five structural symbols", rechnen="Four arithmetic operations on fractions",
        index="Eleven operator roles", typ="Input → Output",
        status="These roles come from Operator Logic v1.1. Each signature shows the input and output types. The use of each role in HRC-Q requires a separate check.",
        regel=["Return the input unchanged.", "Give both branches the same input and pair their results.",
               "Pass the first result to the second step.", "Read the first value of the pair.", "Read the second value of the pair."],
        namen=["Addition", "Subtraction", "Multiplication", "Division"],
        sperre="For division, the second value must be nonzero.",
        sprache=["two", "gives", "three halves", "the pair three halves and two", "nine quarters", "seven halves", "minus one half", "three", "three quarters"],
        schrift="Typeface", typen={"Weg":"Path", "Reihe":"Sequence", "Richtung":"Direction", "Bericht":"Report"},
        rollen=["Drift", "Cut-Off", "Semantics", "Invariance", "Slip", "Flow", "Anchor", "Atlas / Residual", "Crystallizer", "Resonance", "Integrity"],
        zeichen=["Identity", "Fork", "Sequence", "Left component", "Right component"],
    ),
    "RU": dict(
        titel="Знаки и правила чтения",
        start="Во всех примерах на вход подаётся 3/2. Число 2 обозначает константу. Стрелка указывает на результат.",
        struktur="Пять структурных знаков", rechnen="Четыре действия с дробями",
        index="Одиннадцать ролей операторов", typ="Вход → Выход",
        status="Роли взяты из «Логики операторов» версии 1.1. Для каждой роли указаны типы входных и выходных данных. Применимость каждой роли в HRC-Q проверяется отдельно.",
        regel=["Сохранить входное значение.", "Передать одно значение в обе ветви и составить пару из результатов.",
               "Передать результат первого шага на вход второго.", "Выбрать первый элемент пары.", "Выбрать второй элемент пары."],
        namen=["Сложение", "Вычитание", "Умножение", "Деление"],
        sperre="При делении второе число должно быть отлично от нуля.",
        sprache=["два", "результат", "три вторых", "пара из трёх вторых и двух", "девять четвёртых", "семь вторых", "минус одна вторая", "три", "три четвёртых"],
        schrift="Шрифт", typen={"Weg":"Путь", "Reihe":"Ряд", "Richtung":"Направление", "Bericht":"Отчёт", "Bit":"Бит"},
        rollen=["Дрейф", "Отсечение", "Семантика", "Инвариантность", "Скольжение", "Поток", "Якорь", "Атлас / остаток", "Кристаллизатор", "Резонанс", "Целостность"],
        zeichen=["Тождественное отображение", "Разветвление", "Композиция", "Первая проекция", "Вторая проекция"],
    ),
    "ZH": dict(
        titel="符号与读法",
        start="所有示例的输入都是 3/2。式中的 2 表示常数二。箭头指向运算结果。",
        struktur="五个结构符号", rechnen="分数的四则运算", index="十一种算子角色", typ="输入 → 输出",
        status="这些角色来自《算子逻辑》1.1 版。每项列出输入和输出的类型。各角色能否用于 HRC-Q，需要逐一验证。",
        regel=["原样返回输入值。", "将同一输入传给两条分支，把结果组成有序对。", "将第一步的结果传给第二步。",
               "取有序对的第一个分量。", "取有序对的第二个分量。"],
        namen=["加法", "减法", "乘法", "除法"], sperre="做除法时，第二个数不能为零。",
        sprache=["二", "得到", "二分之三", "由二分之三和二组成的有序对", "四分之九", "二分之七", "负二分之一", "三", "四分之三"],
        schrift="字体", typen={"Weg":"路径", "Reihe":"序列", "Richtung":"方向", "Bericht":"报告", "Bit":"比特"},
        rollen=["漂移", "截断", "语义", "不变性", "滑移", "流动", "锚点", "图册 / 余项", "结晶器", "共振", "完整性"],
        zeichen=["恒等", "分支", "顺序组合", "左投影", "右投影"],
    ),
}

CSS = """
@font-face{font-family:"HRC-Operatorenschrift";src:url(data:font/ttf;base64,@FONT@) format("truetype");font-style:normal;font-weight:400;font-display:swap;unicode-range:U+E100-E10F}
#zeichen{color:var(--ink,#172e37);line-height:1.42;scroll-margin-top:1rem}
#zeichen .zt-note{color:var(--muted,#475e64);font-size:.96rem;max-width:83ch}
#zeichen .zt-head{display:flex;flex-wrap:wrap;justify-content:space-between;align-items:baseline;gap:.22rem 1rem;margin:1.25rem 0 .35rem}
#zeichen .zt-head h3{line-height:1.3}
#zeichen .zt-head span{font-size:.92em;color:var(--muted,#475e64)}
#zeichen dl{display:block;border-block:1.5px solid var(--accent,#006053);margin:.42rem 0;font-size:.95rem;background:var(--paper,white)}
#zeichen .zt-row{display:grid;grid-template-columns:16.5rem minmax(0,1fr);align-items:center;gap:.2rem .85rem;padding:.65rem .6rem;break-inside:avoid}
#zeichen .zt-row+.zt-row{border-top:1px solid var(--line,#b8cac6)}
#zeichen dt,#zeichen dd{margin:0;min-width:0;overflow-wrap:anywhere}
#zeichen dt{display:flex;align-items:center;gap:.8rem;color:inherit;line-height:1.23}
#zeichen .zt-mark{display:grid;grid-template-columns:2.55rem 4rem;grid-template-rows:auto auto;align-items:center;justify-items:center;flex:none}
#zeichen .zt-pua{font:400 2.45rem/1 "HRC-Operatorenschrift";grid-row:1/3;color:var(--accent,#006053);user-select:none}
#zeichen .zt-token{font:700 1.15rem/1.1 var(--mono,monospace);color:var(--accent,#006053)}
#zeichen .zt-cp{font:400 .78rem/1.35 var(--mono,monospace);color:var(--muted,#475e64);white-space:nowrap}
#zeichen .zt-data{display:grid;grid-template-columns:minmax(0,1fr) 13.8rem;align-items:center;gap:.24rem .8rem}
#zeichen .zt-rule code{display:block;color:var(--muted,#475e64);font-size:.93em;margin-top:.12rem}
#zeichen .zt-demo{font-size:1em;font-weight:600;white-space:normal;color:var(--ink,#172e37)}
#zeichen .zt-demo b{color:var(--accent,#006053);white-space:nowrap}
#zeichen .zt-number .zt-token{font-size:1.55rem;grid-column:1/3}
#zeichen .zt-number .zt-cp{grid-column:1/3}
#zeichen .zt-number .zt-rule code{color:inherit;margin:0;font-size:1em}
#zeichen .zt-roles{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));column-gap:1.4rem}
#zeichen .zt-roles .zt-row{grid-template-columns:minmax(0,1fr) auto;gap:.4rem;padding:.48rem .35rem}
#zeichen .zt-roles .zt-row:nth-child(2){border-top:none}
#zeichen .zt-roles dt{gap:.52rem}
#zeichen .zt-roles dd{font-size:.94em;line-height:1.25;color:var(--muted,#475e64);text-align:right}
#zeichen .zt-roles .zt-pua{font-size:2.12rem}
#zeichen .zt-credit{margin-top:.65rem;font-size:.83rem;color:var(--muted,#475e64)}
@media screen and (max-width:60rem){
 #zeichen .zt-roles{display:block}
 #zeichen .zt-roles .zt-row:nth-child(2){border-top:1px solid var(--line,#b8cac6)}
 #zeichen .zt-data{grid-template-columns:minmax(0,1fr)}
}
@media screen and (max-width:40rem){
 #zeichen .zt-row,#zeichen .zt-roles .zt-row{grid-template-columns:minmax(0,1fr);padding:.75rem .45rem}
 #zeichen .zt-data{gap:.4rem}
 #zeichen .zt-demo{padding:.32rem .48rem;background:var(--wash,#e6f3ef)}
 #zeichen .zt-roles dd{text-align:left;padding-left:7.08rem}
 #zeichen .zt-roles .zt-row{gap:.08rem}
}
@media screen and (max-width:21rem){#zeichen .zt-roles dd{padding-left:0}}
@media print{
 #zeichen{break-before:page;margin-top:0;line-height:1.22;color:#142930}
 #zeichen h2{margin:0 0 5pt;font-size:19pt}
 #zeichen .zt-note{font-size:9.2pt;max-width:none;line-height:1.28}
 #zeichen .zt-head{margin:8pt 0 2pt;gap:2pt 8pt;break-after:avoid}
 #zeichen .zt-head h3{font-size:10.7pt}
 #zeichen .zt-head span{font-size:8.7pt}
 #zeichen dl{margin:3pt 0;font-size:9pt;border-color:#142930}
 #zeichen .zt-row{padding:4pt 2pt;gap:5pt;grid-template-columns:148pt minmax(0,1fr)}
 #zeichen dt{gap:4pt}
 #zeichen .zt-mark{grid-template-columns:23pt 35pt}
 #zeichen .zt-pua,#zeichen .zt-roles .zt-pua{font-size:21pt;color:#142930}
 #zeichen .zt-token{font-size:10pt;color:#142930}
 #zeichen .zt-number .zt-token{font-size:12pt}
 #zeichen .zt-cp{font-size:7.4pt}
 #zeichen .zt-data{grid-template-columns:minmax(0,1fr) 116pt;gap:5pt}
 #zeichen .zt-rule code{font-size:8.6pt;margin-top:1pt}
 #zeichen .zt-roles{column-gap:10pt}
 #zeichen .zt-roles .zt-row{padding:3pt 1pt;gap:3pt}
 #zeichen .zt-roles dt{gap:3pt}
 #zeichen .zt-roles dd{font-size:8.7pt}
 #zeichen .zt-credit{margin:4pt 0 0;font-size:8pt}
}
"""

def _quelle():
    with (ROOT / "Zeichen.csv").open(encoding="utf-8-sig", newline="") as f:
        rows = list(csv.DictReader(f, delimiter=";"))
    keys = ROLLEN + (">", "&", "=", "<1", "<2")
    if [(r["Text"], r["Unicode"]) for r in rows] != [(op, f"U+{0xE100+i:04X}") for i, op in enumerate(keys)]:
        raise ValueError("Textzeichen und Unicode-Adressen stimmen nicht mit der Zeichentafel überein.")
    font = (ROOT / "HRC-Operatorenschrift.ttf").read_bytes()
    if hashlib.sha256(font).hexdigest() != FONT_SHA256:
        raise ValueError("Die Schrift weicht vom geprüften Original ab.")
    return {r["Text"]: r for r in rows}, base64.b64encode(font).decode("ascii")


def abschnitt(lang):
    """Liefert eine eigenständige HTML-Sektion für DE, EN, RU oder ZH."""
    lang = lang.upper()
    if lang not in TEXTE:
        raise ValueError("Sprache muss DE, EN, RU oder ZH sein.")
    t = TEXTE[lang]
    daten, font = _quelle()
    namen = {op:r["Name"] for op,r in daten.items()}
    if lang != "DE":
        namen.update(zip(ROLLEN + STRUKTUR, t["rollen"] + t["zeichen"], strict=True))
    namen.update(zip(RECHNEN, t["namen"], strict=True))
    zwei, ergibt, *zahlen = t["sprache"]
    sprech = dict(zip(("3/2","(3/2, 2)","9/4","7/2","−1/2","3","3/4"), zahlen, strict=True))
    sprech["2"] = zwei

    def kopf(key, extra=""):
        zusatz = f'<span>{escape(t[extra])}</span>' if extra else ""
        return f'<div class="zt-head"><h3 id="zt-{key}">{escape(t[key])}</h3>{zusatz}</div>'

    def zeichen(op):
        adresse = daten[op]["Unicode"] if op in daten else f"U+{ord(op):04X}"
        glyph = (f'<span class="zt-pua" aria-hidden="true">{chr(int(adresse[2:],16))}</span>'
                 if op in daten else "")
        return (f'<dt><span class="zt-mark">{glyph}<code class="zt-token">{escape(op)}</code>'
                f'<span class="zt-cp">{adresse}</span></span><span>{escape(namen[op])}</span></dt>')

    def beispiel(op):
        wort, wert = BEISPIELE[op]
        teile = [zwei if token == "2" else namen[token] for token in wort.split()]
        label = ("，" if lang == "ZH" else ", ").join(teile + [ergibt, sprech[wert]])
        return (f'<code class="zt-demo" role="math" aria-label="{escape(label)}">{escape(wort)} '
                f'<b>→ {escape(wert)}</b></code>')

    def block(key, keys, css):
        out = [f'<dl class="{css}" aria-labelledby="zt-{key}">']
        for i, op in enumerate(keys):
            out.append(f'<div class="zt-row">{zeichen(op)}')
            if op in ROLLEN:
                typ = daten[op]["Regel"]
                for alt, neu in t["typen"].items():
                    typ = typ.replace(alt, neu)
                out.append(f'<dd>{escape(typ)}</dd>')
            else:
                if op in STRUKTUR:
                    funktion = daten[op]["Regel"].split("   ")[1]
                    if op in ("&", ">"):
                        funktion = f"u v {op}   x ↦ {funktion}"
                    detail = escape(t["regel"][i])
                else:
                    funktion = f"(a,b) ↦ a {op} b"
                    detail = ""
                out.append(f'<dd class="zt-data"><span class="zt-rule">{detail}'
                           f'<code>{escape(funktion)}</code></span>{beispiel(op)}</dd>')
            out.append('</div>')
        out.append('</dl>')
        return "\n".join(out)

    return "\n".join((
        f'<section id="zeichen" lang="{lang.lower()}" tabindex="-1" aria-labelledby="zt-titel">',
        '<style>' + CSS.replace("@FONT@", font) + '</style>',
        f'<h2 id="zt-titel">{escape(t["titel"])}</h2>',
        f'<p class="zt-note">{escape(t["start"])}</p>',
        kopf("struktur"), block("struktur", STRUKTUR, "zt-structure"),
        kopf("rechnen", "sperre"), block("rechnen", RECHNEN, "zt-number"),
        kopf("index", "typ"), f'<p class="zt-note">{escape(t["status"])}</p>',
        block("index", ROLLEN, "zt-roles"),
        f'<p class="zt-credit">{t["schrift"]} · HRC-Operatorenschrift · Daniel Bauer · CC BY-SA 4.0</p>',
        '</section>',
    ))


if __name__ == "__main__":
    print(abschnitt(sys.argv[1] if len(sys.argv) > 1 else "DE"))
