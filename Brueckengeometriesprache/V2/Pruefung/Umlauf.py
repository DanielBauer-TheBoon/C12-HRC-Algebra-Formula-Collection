"""Prüfung einer vorgegebenen positiven Vierteldrehfolge und ihres Rückwegs.
Die Testdatei enthält Modellwerte. Keine Messdaten oder digitale Signatur.
python3 Umlauf.py [Pfad/zum/Protokoll.json]  oder  python3 Umlauf.py --erzeugen
"""
from itertools import product
from pathlib import Path
from copy import deepcopy
import sys, json, hashlib

D=Path(__file__).resolve().parent
def sha(data):
    return hashlib.sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest()

# Vom Prüfling unabhängig festgelegte Kontaktfolge der markierten Ecke.
ecken=[[9,8,7],[7,9,7],[6,7,7],[8,6,7],[9,8,7]]
basis=[list(p) for p in product((9,10),(8,9),(7,8))]
# Eckkennungen, dann alle Rand- und Innenzellen eines beschrifteten Würfels.
zellen={''.join(w):[i for i,b in enumerate(product('01',repeat=3))
              if all(x=='*' or x==y for x,y in zip(w,b))] for w in product('01*',repeat=3)}
kontrakt={'Muster':'W16-Z-01','Mitte_doppelt':[15,15,15],'Achse':[0,0,1],
          'Massstab':'1','Rahmen':'XYZ rechtshaendig','Objekt':'Vollwuerfel, A = 000',
          'Schritte':[3,3,3,3,-3,-3,-3,-3]}
def vor(p):x,y,z=p;return [15-y,x,z]
def rueck(p):x,y,z=p;return [y,15-x,z]
def paket(ps):
    return {k:[ps[j] for j in v] for k,v in zellen.items()}
def spur():
    ps=deepcopy(basis);zeilen=[];t=0
    for i,k in enumerate([0]+kontrakt['Schritte']):
        t+=k
        if k:ps=list(map(vor if k>0 else rueck,ps))
        zeilen.append({'i':i,'Schritt':k,'Zaehler':t,'Rest':t%12,
                      'Ecken':deepcopy(ps),'Zellbild_SHA256':sha(paket(ps))})
    return dict(Vorgabe=deepcopy(kontrakt),Lagen=zeilen)

# Separater Sollweg aus dem Startpunkt, ohne Iteration der Übergangsfunktion.
def ziel(p,k):
    x,y,z=p; u,v=2*x-15,2*y-15
    a,b=[(u,v),(-v,u),(-u,-v),(v,-u)][k%4]
    return [(15+a)//2,(15+b)//2,z]

class Sperre(ValueError):pass
def pruefe(obj):
    def ok(b,r):
        if not b:raise Sperre(f'Schritt {i} | {r}')
    i=0
    ok(isinstance(obj,dict) and set(obj)=={'Vorgabe','Lagen'},'Format')
    ok(sha(obj['Vorgabe'])==sha(kontrakt),'Mitte, Achse, Rahmen, Maßstab, Plan oder Objekt')
    rows=obj['Lagen']
    ok(isinstance(rows,list),'Lagenliste')
    counts=[0,3,6,9,12,9,6,3,0]
    vorher=None;befund=[]
    for i,t in enumerate(counts):
        ok(len(rows)>i,'Lage fehlt')
        r=rows[i]
        ok(isinstance(r,dict) and set(r)=={'i','Schritt','Zaehler','Rest','Ecken','Zellbild_SHA256'},'Felder')
        ok(all(type(r[name]) is int for name in ['i','Schritt','Zaehler','Rest']),'Zählertyp')
        ok(r['i']==i,'Schrittreihenfolge')
        diff=t-counts[max(i-1,0)]
        ok(r['Schritt']==diff and r['Zaehler']==t and r['Rest']==t%12,'Richtung, Zähler oder Rest')
        ps=r['Ecken'];soll=[ziel(p,t//3) for p in basis]
        ok(type(ps) is list and len(ps)==8 and all(type(p) is list and len(p)==3 and
           all(type(x) is int and 0<=x<16 for x in p) for p in ps),'Gitter und acht Ecken')
        x,y,z=ps[0];u,v=2*x-15,2*y-15
        ok(z==7 and u*u+v*v==10,'Höhe oder Querabstand')
        if vorher is not None:
            a,b=vorher
            ok((a*u+b*v,a*v-b*u)==(0,10 if diff==3 else -10),'Vierteldrehung oder Richtung')
        vorher=u,v
        ok(ps[0]==ecken[t//3],'Markenpunkt')
        ok(ps==soll,'Objektlage oder Eckenzuordnung')
        ok(sha(paket(soll))==r['Zellbild_SHA256'],'27 Zellzuordnungen')
        befund.append((i,t,tuple(ecken[t//3]),tuple(ps[0]),sum((u-v)**2 for u,v in zip(soll[0],ps[0]))))
    ok(len(rows)==9,'Zusätzliche Schritte')
    return befund

def fehlerproben(obj):
    def falsch(k,r,v):
        b=deepcopy(obj);b['Lagen'][k][r]=v
        return b
    a=deepcopy(obj);a['Vorgabe']['Mitte_doppelt'][0]+=1
    e=deepcopy(obj);e['Vorgabe']['Achse']=[1,0,0]
    l=deepcopy(obj);l['Lagen'].pop(2)
    s=deepcopy(obj)
    for k in range(1,9):
        s['Lagen'][k]=dict(s['Lagen'][0],i=k)
    d=deepcopy(obj)
    for k in range(5,9):
        d['Lagen'][k]=dict(d['Lagen'][k-4],i=k,Zaehler=3*k)
    t=deepcopy(obj);t['Lagen'][1]['Ecken'][3],t['Lagen'][1]['Ecken'][4]=t['Lagen'][1]['Ecken'][4],t['Lagen'][1]['Ecken'][3]
    for name,b in [('Stillstand',s),('Doppelumlauf',d),('Falsche Achse',e),('Falsche Mitte',a),
       ('Rückwärts statt vorwärts',falsch(1,'Ecken',[rueck(p) for p in basis])),
       ('Fehlende Lage',l),('Falsche Ecke',t),('Nur Rest statt Gesamtzähler',falsch(4,'Zaehler',0)),
       ('Falsches Zellbild',falsch(2,'Zellbild_SHA256','x')),('Fehler im Rückweg',falsch(7,'Schritt',3))]:
        try:pruefe(b)
        except Sperre as exc:print('Erkannt |',name,'|',exc)
        else:raise ValueError(name)
def main():
    if sys.argv[1:]==['--erzeugen']:
        (D/'Protokoll.json').write_text(json.dumps(spur(),indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
    path=Path(sys.argv[1]) if len(sys.argv)>1 and sys.argv[1]!='--erzeugen' else D/'Protokoll.json'
    obj=json.loads(path.read_text(encoding='utf-8'))
    try:werte=pruefe(obj)
    except Sperre as fehler:raise SystemExit('STOPP | '+str(fehler))
    print('Schritt | Zähler | Soll | Ist | Fehlerquadrat')
    for zeile in werte:print(' | '.join(map(str,zeile)))
    print('FULLCIRCLE | Lage 4 | +12 | Windung +1 | 27/27 Zellen am Ausgangsort')
    print('FULLCLOSE | Lage 8 | Gesamtzähler 0 | Rahmen, Objekt und Markierung zurück')
    print('Die Anzahl ausgeführter Vierteldrehungen bleibt 8.')
    for p in product(range(16),repeat=3):
        q=list(p)
        for j in range(1,5):
            q=vor(q)
            if q!=ziel(p,j) or rueck(q)!=ziel(p,j-1):raise ValueError(p)
    print('4.096 Gitterpunkte | 16.384 Viertelschritte mit Umkehrung | OK')
    fehlerproben(obj)
    print('PASS_SCOPED')
if __name__=='__main__':main()
