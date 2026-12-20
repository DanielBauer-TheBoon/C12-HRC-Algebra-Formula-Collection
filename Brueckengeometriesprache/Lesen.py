"""Offline-Ausgaben aus Register, Rechentafel und Sprachfassungen erzeugen."""
from html import escape
from html.parser import HTMLParser
from pathlib import Path
import sys, csv, re
import formentafel, zeichentafel

D = Path(__file__).resolve().parent
LANG = dict(DE='Deutsch', EN='English', RU='Русский', ZH='简体中文')
S = {
'DE': ['Alpha','Rechenprobe','Zeichen','Grundformen','Buchbeispiele','Rechenwege','Eingabe','Befehlsfolge',
'Die aufklappbaren Zeilen zeigen 39 Teilrechnungen. Ein Unterstrich steht für eine Rechnung mit festen Zahlen. Die Bits codieren die Befehle. Die Eingabe legt fest, ob Platz 0 einen Einzelwert oder den ersten Wert eines Paars bezeichnet. Bei B02 und K10 ist die Zahl der ganzen Umläufe vorgegeben. K12 prüft die Reste für die drei Indizes 0, 1 und 2.'],
'EN': ['Alpha','Try it','Notation','Shapes','Book examples','Calculations','Input','Instructions',
'Expand the rows to see 39 individual calculations. An underscore marks a calculation with constants only. The bits encode the instructions. The input determines whether slot 0 refers to a scalar or the first value of a pair. B02 and K10 use a fixed number of full cycles. K12 checks the residuals for indices 0, 1 and 2.'],
'RU': ['Альфа','Проверка','Обозначения','Фигуры','Примеры из книги','Вычисления','Входные данные','Команды',
'Раскройте строки, чтобы увидеть 39 отдельных вычислений. Знак подчёркивания обозначает вычисление с одними константами. Биты кодируют команды. По входным данным определяется, что означает позиция 0 — отдельное число или первый элемент пары. В B02 и K10 число полных оборотов задано заранее. В K12 проверяются остатки для индексов 0, 1 и 2.'],
'ZH': ['Alpha 版','试算','符号','基本图形','书中示例','计算过程','输入','指令序列',
'展开各行可查看 39 项分步计算。下划线表示只用常数计算。比特串编码的是指令，输入决定位置 0 表示单个数还是数对的第一项。B02 和 K10 的完整周期数预先给定。K12 检验索引 0、1、2 对应的余量。']}
STYLE="""
nav.index,nav.index div{display:flex;flex-wrap:wrap;gap:.45rem 1rem;align-items:baseline}
nav.index{justify-content:space-between;font-size:.92rem;padding:.8rem 0;border-bottom:1px solid var(--line)}
nav.index [aria-current]{font-weight:bold;text-decoration:none;color:var(--ink)}
#formen td:before{content:none}
#buch details{margin-top:.45rem;font-size:.89rem}
#buch summary{cursor:pointer;color:var(--accent);font-weight:bold}
#buch .weg{padding:.65rem;background:var(--wash);margin:.5rem 0;overflow-wrap:anywhere}
#buch .weg code{display:block;color:var(--ink);font-weight:normal;white-space:normal;overflow-wrap:anywhere;margin:.28rem 0}
#buch .weg .bits{font-size:.77rem;line-height:1.55}
@media print{nav.index,#buch details{display:none}}
"""
def read(name):return (D/name).read_text(encoding="utf-8-sig")
def rows(name):return [r.split('\t') for r in read(name).splitlines()]
def csvdata(name):return list(csv.DictReader(read(name).splitlines(),delimiter=';'))
def key(lang):return [(r[0],r[2]) for r in rows(lang+'.tsv')]

ref=key('DE')
ids=[i for i,r in ref]
assert ids==['B%02d'%i for i in range(1,5)]+['K%02d'%i for i in range(1,13)]
buch=csvdata('Buchindex.csv')
assert len(buch)==len({r['ID'] for r in buch})==200
assert [r['ID'] for r in buch if r['Vergleich_01']=='Beispiel']==ids
data=rows('Sprachtabelle.tsv')[1:]
assert len(data)==len({r[0] for r in data})==39
assert list(dict.fromkeys(r[0].split('.')[0] for r in data))==ids
k=csvdata('Kantenlogik.csv')
rollen={r['Text'] for r in csvdata('Zeichen.csv')[:11]}
assert len(k)==121 and {(r['von'],r['nach']) for r in k}=={(a,b) for a in rollen for b in rollen}
assert [sum(int(r[t]) for r in k) for t in ['Folge','Gabel']]==[25,43]

class Anker(HTMLParser):
    def __init__(self):
        super().__init__();self.ids=set();self.links=set()
    def handle_starttag(self,tag,attrs):
        z=dict(attrs)
        if 'id' in z:
            assert z['id'] not in self.ids,z['id']
            self.ids.add(z['id'])
        if z.get('href','').startswith('#'):self.links.add(z['href'][1:])
        for a in ['for','aria-labelledby','aria-describedby']:self.links.update(z.get(a,'').split())

def build(lang,einzeln=False):
    assert key(lang)==ref
    s=S[lang]
    h=read(('Vorschau' if lang=='DE' else lang)+'.vorlage')
    assert h.count('@@ROWS@@')==1 and (s[0]+' · 0.1.0</span>') in h
    nav=' '.join(f'<a href="#{ref}">{escape(title)}</a>' for ref,title in zip(['probe','zeichen','formen','buch'],s[1:5]))
    edition=[]
    for tag,n in LANG.items():
        attr=' aria-current="page"' if lang==tag else ''
        edition.append(f'<a lang="{tag.lower()}" href="{tag}.html"{attr}>{n}</a>')
    if einzeln:edition=[]
    h=h.replace('</header>',f'</header><nav class="index"><div>{nav}</div><div>{" ".join(edition)}</div></nav>')
    css=[STYLE]
    def fragment(module):
        text=module.abschnitt(lang)
        css.extend(re.findall('<style>(.*?)</style>',text,re.S))
        return re.sub('<style>.*?</style>','',text,flags=re.S)
    h,count=re.subn('<section class="legend".*?</section>',lambda _:fragment(zeichentafel),h,flags=re.S)
    assert count==1
    h=h.replace('<section id="buch"',fragment(formentafel)+'\n<section id="buch"')
    h=h.replace('</head>','<style>'+'\n'.join(css)+'</style></head>')
    table=[]
    for i,name,ans,note in rows(lang+'.tsv'):
        w=[]
        for rid,x,word,soll,binstr in data:
            if not rid.startswith(i+'.'):continue
            w.append(f'<div class="weg" id="r-{rid}"><b>{rid}</b> · {s[6]} <b>{escape(x)}</b>'
                     f'<code>{escape(word)}</code> → <b>{escape(soll)}</b><br>{s[7]} · {len(binstr)} bit'
                     f'<code class="bits">{binstr}</code></div>')
        extra=f'<details><summary>{s[5]} ({len(w)})</summary>{"".join(w)}</details>'
        table.append(f'<tr id="b-{i}"><td>{i}</td><td>{escape(name)}</td><td>{escape(ans)}</td><td>{escape(note)}{extra}</td></tr>')
    h=h.replace('@@ROWS@@','\n'.join(table)).replace('<table>\n<colgroup>',f'<p class="foot">{s[8]}</p>\n<table>\n<colgroup>')
    assert s[8] in h and h.count('class="bits"')==39 and h.count('<details>')==16
    parser=Anker();parser.feed(h);parser.close()
    assert parser.links<=parser.ids,parser.links-parser.ids
    return h.encode('utf-8')

if __name__=='__main__':
    check='--check' in sys.argv
    for lang in LANG:
        p=D/'Lesen'/(lang+'.html')
        out=build(lang)
        if check:assert p.read_bytes()==out,p
        else:p.parent.mkdir(exist_ok=True);p.write_bytes(out)
    p=D/'HRC-Q_Brueckengeometriesprache_Alpha_DE.html'
    out=build('DE',True)
    if check:assert p.read_bytes()==out,p
    else:p.write_bytes(out)
    print('DE EN RU ZH | 16 Ergebnisse je Ausgabe | 39 Rechenwege | 200 Buchkennungen | 121 Rollenpaare')
