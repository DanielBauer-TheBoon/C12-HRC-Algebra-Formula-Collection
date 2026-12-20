"""HRC-Q V2. Lokaler Adapter für einheitliche Koordinaten, keine externen Pakete."""
from fractions import Fraction
from itertools import product
from .formsprache import (Form, Verbund, binden, trennen, linear, raum, wuerfel,
                          lauf, lies, wort, uebersetze, zaehlen, zweite)
__version__='0.2.0a1'

def _check(ok,text):
    if not ok: raise ValueError(text)

def _menge(liste,achsen):
    _check(isinstance(liste,list),'Liste von Adressen erforderlich')
    out=set()
    for p in liste:
        _check(isinstance(p,list) and len(p)==len(achsen) and all(type(k) is int and 0<=k<=30 for k in p),
               'Ganzzahlige Doppelkoordinaten von 0 bis 30 erwartet')
        _check(tuple(p) not in out,'Doppelte Adresse')
        out.add(tuple(p))
    return frozenset(out)

def _form(obj):
    _check(type(obj) is dict and set(obj)=={'achsen','zellen','einheit','rahmen'},'Felder der Eingabe prüfen')
    for n in ('achsen','einheit','rahmen'):
        _check(type(obj[n]) is str and obj[n].strip() and obj[n].strip()==obj[n],'Fehlende oder ungültige Kennung')
    return Form(obj['achsen'],_menge(obj['zellen'],obj['achsen']))

def _liste(z):
    return [list(p) for p in sorted(z)]

def _paar(a,b):
    f,g=_form(a),_form(b)
    _check(a['rahmen']==b['rahmen'] and a['einheit']==b['einheit'],'Verschiedene Rahmen oder Einheiten')
    _check(set(f.achsen)&set(g.achsen),'Keine gemeinsame Achse')
    return f,g

def kreuz(a,b):
    """Verbinde über alle gemeinsamen Achsen. Gleiche Kennungen müssen dieselbe Geometrie meinen."""
    f,g=_paar(a,b)
    v=binden(f,g)
    return dict(a=v.a,b=v.b,achsen=v.form.achsen,einheit=a['einheit'],rahmen=a['rahmen'],
                zellen=_liste(v.form.zellen),rest_a=_liste(v.links),rest_b=_liste(v.rechts))

def zurueck(d):
    """Liest das JSON-Ergebnis zurück und prüft beim Wiederbinden seine Konsistenz."""
    _check(type(d) is dict and set(d)=={'a','b','achsen','rahmen','einheit','zellen','rest_a','rest_b'},
           'Ergebnisfelder prüfen')
    _check(all(type(d[t]) is str and d[t].strip() and d[t].strip()==d[t] for t in ('a','b','achsen','rahmen','einheit')),
           'Ungültige Kennung')
    _check(set(d['a'])&set(d['b']),'Keine gemeinsame Achse')
    v=Verbund(Form(d['achsen'],_menge(d['zellen'],d['achsen'])),d['a'],d['b'],
              _menge(d['rest_a'],d['a']),_menge(d['rest_b'],d['b']))
    return tuple(dict(achsen=f.achsen,einheit=d['einheit'],rahmen=d['rahmen'],zellen=_liste(f.zellen))
                 for f in trennen(v))

def pruefe(a,b,d):
    """Vergleich durch unabhängige Prüfung aller Zieladressen, höchstens 31³."""
    f,g=_paar(a,b)
    z=f.achsen+''.join(i for i in g.achsen if i not in f.achsen)
    def proj(p,t):return tuple(p[z.index(c)] for c in t)
    bereiche=[]
    for c in z:
        o=f if c in f.achsen else g
        i=o.achsen.index(c)
        bereiche.append(sorted({p[i] for p in o.zellen}))
    treffer={p for p in product(*bereiche) if proj(p,f.achsen) in f.zellen and proj(p,g.achsen) in g.zellen}
    try:
        l,r=zurueck(d)
        return (_form(l)==f and _form(r)==g and d['einheit']==a['einheit'] and d['rahmen']==a['rahmen']
                and d['achsen']==z and _menge(d['zellen'],z)==treffer)
    except ValueError:
        return False

def vergleiche(a,b):
    """Exakte Gleichheit über Kreuzprodukte. Keine implizite Gleitkommarundung."""
    _check(all(type(u) in (str,int,Fraction) for u in (a,b)),'Rationale Eingaben als Text, Integer oder Fraction angeben')
    try:x,y=Fraction(a),Fraction(b)
    except (ValueError,ZeroDivisionError) as e:raise ValueError('Kein gültiger Bruch') from e
    return x.numerator*y.denominator==y.numerator*x.denominator

