"""Eigenständige Zahlenprüfung zu B01–B04 und K01–K12 der Ausgabe vom 12.12.2026.
python3 Zweitlauf/Gegenrechnung.py Alpha A_Buch.md
Liest nur Buchindex und Sprachtabelle. Referenzdaten sind aus der angegebenen
Buchfassung übertragen. Die Tabellen-Sollwerte dienen allein dem Schlussvergleich.
"""
import argparse
import csv
from fractions import Fraction as Q
import hashlib
from itertools import combinations
from operator import add, sub, mul, truediv
from pathlib import Path
import re

BUCH_SHA = '91aa333dbe4631710fb1c8d5cb621580df312a3d829e0803207f46595fa9a065'
OPS = dict(zip('+−×÷', (add, sub, mul, truediv)))


def pruefe(ok, meldung):
    if not ok:
        raise ValueError(meldung)


def buchpruefung(alpha, buch):
    daten = buch.read_bytes()
    pruefe(hashlib.sha256(daten).hexdigest() == BUCH_SHA, 'Andere Buchfassung')
    zeilen = daten.decode('utf-8-sig').splitlines()
    abschnitte = [(i, *s[5:].split(' · ', 1)) for i, s in enumerate(zeilen, 1)
                  if s.startswith('#### ')]
    with (alpha / 'Buchindex.csv').open(encoding='utf-8-sig', newline='') as f:
        index = list(csv.DictReader(f, delimiter=';'))
    quelle = [(int(r['Buchzeile']), r['ID'], r['Buchtitel']) for r in index]
    pruefe(len(quelle) == len({t[1] for t in quelle}) == 200 and quelle == abschnitte,
           'Kennungen, Zeilen oder Titel abweichend')
    print('Buch | SHA-256 OK | 200/200 Kennungen, Zeilen und Titel')
    return {k: zeilen[i+1] for i, k, _ in abschnitte}, index


def referenzen(aufgaben):
    """Pro Zeile werden zuerst die Eingaben und das Resultat ohne Alpha berechnet."""
    daten = {}
    def serie(id_, *werte):
        for j, (args, wert) in enumerate(werte):
            daten[id_+'.'+chr(97+j)] = tuple(map(Q, args)), Q(wert)

    a, b, d = map(Q, re.findall(r'\d+/\d+', aufgaben['B01']))
    serie('B01', ((), a-b), ((), a/d))
    k = int(re.search(r'k=(\d+)', aufgaben['B02'])[1])
    ort = (k+3) % 12
    serie('B02', ((k,), ort), ((k,), Q(ort, 12)))
    quadranten = (18, 16, 18, 0)
    serie('B03', ((), 4*sum(quadranten, Q())/72))
    n, nenner, skala = map(int, re.findall(r'=(\d+)', aufgaben['B04']))
    p = Q(n*skala, nenner)
    serie('B04', ((n,), p), ((n,), -p), ((p,-p), sum([p,-p]*12)))

    a, b = Q('0.1'), Q('0.2')
    # K01 verwendet das im Buch angegebene Binär64-Vergleichspaar.
    q64 = Q(1351079888211149, 4503599627370496)
    serie('K01', ((a,b), a+b), ((a+b,q64), a+b-q64))
    xy = tuple(map(int, re.findall(r'\d+', aufgaben['K02'])))
    serie('K02', (xy, sum(v**2 for v in xy)))
    x = Q(5+1, 2+1)
    y = x-1
    serie('K03', ((), x), ((), y), ((x,y), 2*x+y-5), ((x,y), x-y-1))
    m = Q(1+2, 2)
    serie('K04', ((m,), m**2-2), ((m,), (1*m+0)*m-2), ((1,), 1**2-2), ((2,), 2**2-2))
    # K05 über den vollständigen orientierten Umlauf von G01.05.
    g = aufgaben['G01.05']
    s = int(re.search(r'Nenner (\d+)',g)[1])
    q = [(Q(int(a),s), Q(int(b),s)) for a,b in re.findall(r'\((\d+),(\d+)\)',g)]
    polygon = []
    for _ in range(4):
        polygon += q[:-1]
        q = [(-y,x) for x,y in q]
    pruefe(len(polygon)==12, 'G01.05')
    fl = sum((x-u)*(y+v) for (x,y),(u,v) in zip(polygon,polygon[1:]+polygon[:1]))/2
    serie('K05', ((),fl), ((fl,),fl-12*Q(1,4)))
    serie('K06', ((),2*Q(2*1,3)))
    ring = [(-1)**i for i in range(12)]
    lap = [2*v-ring[i-1]-ring[(i+1)%12] for i,v in enumerate(ring)]
    amp = Q(sum(v*w for v,w in zip(ring,lap)),12)
    serie('K07', ((ring[0],ring[1]),Q(sum(lap),12)), ((ring[0],ring[1]),lap[0]),
          ((ring[1],ring[0]),lap[1]), ((lap[0],lap[1]),amp))
    links = Q((4-1)*(2*4-1),6*4**2)
    f = [Q(i,4)**2 for i in range(5)]
    trapez = sum(a+b for a,b in zip(f,f[1:]))/8
    serie('K08', ((),links), ((),trapez), ((links,),links-Q(1,3)), ((trapez,),trapez-Q(1,3)))
    q = Q(re.search(r'q=(-?\d+/\d+)',aufgaben['K09'])[1])
    ganz = 1/(1-q)
    teil = sum(q**i for i in range(3))
    serie('K09', ((q,),ganz), ((q,),teil), ((q,),ganz-teil))
    # Die Programme für B02 und K10 beziehen sich auf feste Eingaben.
    urbild, = [i for i in range(7) if (3*i)%7 == 4]
    serie('K10', ((urbild,),3*urbild%7), ((4,),pow(3,-1,7)*4%7))
    serie('K11', ((),len(list(combinations(range(4),2)))))
    ziel = Q(re.search(r'Zielwert \$(\d+/\d+)',aufgaben['K12'])[1])
    # Den Nenner 2 auch für ganze Werte beibehalten, da Kreuzproduktreste geprüft werden.
    serie('K12', *[((i,),i*ziel.denominator-2*ziel.numerator) for i in range(3)])
    return daten


def schrift(text, args):
    """Von rechts rekursiv lesen. Eine Gabel bindet zwei Eingabeausdrücke."""
    rest = text.split()
    befehle = []
    def lies():
        token = rest.pop()
        if token == '>':
            op = rest.pop()
            pruefe(op in OPS and rest.pop() == '&', 'Gabel/Operator')
            rechts = lies()
            links = lies()
            befehle.append(op)
            return OPS[op](links,rechts)
        if token in ('=', '<1', '<2'):
            pruefe(len(args)==(1 if token=='=' else 2), 'Eingabearität')
            i = int(token=='<2')
            befehle.append(('var',i))
            return args[i]
        wert = int(token)
        befehle.append(('q',wert,1))
        return Q(wert)
    # Der Rechtsleser erzeugt den Befehl für den rechten Teil zuerst.
    # Deshalb wird für den Strukturvergleich ein Baum aus der Befehlsliste gebildet.
    wert = lies()
    pruefe(not rest, 'Zusätzliche Textzeichen')
    def baum():
        op = befehle.pop()
        return (op,baum(),baum()) if isinstance(op,str) else op
    return wert, baum()


def binaer(bits, args):
    """Unabhängige Vorwärtsdekodierung mit Wertestapel, ohne Aufruf des Textlesers."""
    pruefe(set(bits) <= {'0','1'}, 'Ungültiges Bit')
    strom = iter(map(int,bits))
    def nat():
        n = 0
        stelle = 1
        while next(strom):
            n += stelle*(1+next(strom))
            stelle *= 2
        return n
    pruefe(next(strom)==1, 'Kein Programm')
    stapel = []
    for _ in range(nat()):
        if next(strom):
            op = '+−×÷'[next(strom)*2 + next(strom)]
            b, tb = stapel.pop()
            a, ta = stapel.pop()
            stapel.append((OPS[op](a,b),(op,ta,tb)))
        elif next(strom):
            i = nat()
            stapel.append((args[i], ('var',i)))
        else:
            negativ = next(strom)
            z, d = nat(), nat()+1
            if negativ:
                z = -z-1
            stapel.append((Q(z,d),('q',z,d)))
    pruefe(next(strom,None) is None and len(stapel)==1, 'Ungültiges Ende')
    return stapel[0]


def main(alpha,buch):
    aufgaben,index = buchpruefung(alpha,buch)
    refs = referenzen(aufgaben)
    ids = {i.split('.')[0] for i in refs}
    pruefe(len(refs)==39 and len(ids)==16 and
           all(r['Vergleich_01']==('Beispiel' if r['ID'] in ids else 'Nur Index') for r in index),
           'Umfang oder Indexstatus')
    with (alpha/'Sprachtabelle.tsv').open(encoding='utf-8-sig', newline='') as f:
        zeilen = list(csv.DictReader(f, delimiter='\t'))
    pruefe([r['ID'] for r in zeilen]==list(refs), 'Kennungen der Rechenwege')
    for r in zeilen:
        i = r['ID']
        args, wert = refs[i]
        try:
            eing = r['Eingabe']
            pruefe(args == (() if eing=='_' else tuple(map(Q,eing.split(',')))), 'Eingabe')
            a, ta = schrift(r['Formsprache'],args)
            b, tb = binaer(r['Bits'],args)
            pruefe(ta==tb, 'Unterschiedliche Programmbäume')
            pruefe(a==b==wert==Q(r['Soll']),f'Werte {a} / {b} / {wert} / {r["Soll"]}')
        except Exception as e:
            raise ValueError(f'{i} – {type(e).__name__} {e}') from e
    print('16 Bucheinträge | 39/39 Eingaben, Programmbäume und Ergebnisse stimmen | PASS_SCOPED')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('alpha', type=Path, nargs='?', default=Path('Alpha'))
    p.add_argument('buch', type=Path, nargs='?', default=Path('A_Buch.md'))
    args = p.parse_args()
    main(args.alpha,args.buch)
