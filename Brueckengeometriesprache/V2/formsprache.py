"""HRC-Q Brückengeometriesprache V2. Python 3.10+, Standardbibliothek.
Gemeinsame Koordinaten und gleicher Maßstab werden vorab vereinbart.
Der Interpreter führt nur die unten aufgelisteten Operationen aus.
"""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
import ast, re, sys

def muss(ok, text):
    if not ok:
        raise ValueError(text)

def achsen(s):
    muss(type(s) is str and 1 <= len(s) <= 3 and
         len(set(s)) == len(s) and set(s) <= set('XYZ'), 'Achsen müssen verschieden und aus XYZ sein')
    return s

def adresse(p,d):
    muss(type(p) is tuple and len(p)==d and
         all(type(k) is int and 0<=k<=30 for k in p),'Ungültige Zelladresse')
    return p

def rand(p):
    for i,k in enumerate(p):
        if k%2:
            for j in (k-1,k+1):
                yield p[:i]+(j,)+p[i+1:]

@dataclass(frozen=True)
class Form:
    achsen: str
    zellen: frozenset
    def __post_init__(self):
        d=len(achsen(self.achsen))
        muss(type(self.zellen) is frozenset,'Zellmenge als frozenset angeben')
        for p in self.zellen:
            adresse(p,d)
            muss(all(r in self.zellen for r in rand(p)),'Unvollständiger Rand')
    @classmethod
    def aus(cls,achsenfolge,*stellen):
        """Ergänzt explizit alle Randzellen. Der normale Konstruktor prüft streng."""
        d=len(achsen(achsenfolge))
        return cls(achsenfolge,frozenset(q for p in stellen for q in product(
            *((k-1,k,k+1) if k%2 else (k,) for k in adresse(p,d)))))
    def wechsel(self,p):
        adresse(p,len(self.achsen))
        if p in self.zellen:
            if any(p in rand(q) for q in self.zellen):return self
        elif not all(r in self.zellen for r in rand(p)):
            return self
        return Form(self.achsen,self.zellen ^ {p})

def proj(p,s,t):
    return tuple(p[s.index(a)] for a in t)

@dataclass(frozen=True)
class Verbund:
    form: Form
    a: str
    b: str
    links: frozenset
    rechts: frozenset

def binden(a,b,unabhaengig=False):
    muss(isinstance(a,Form) and isinstance(b,Form),'Zwei Formen erwartet')
    x,y=a.achsen,b.achsen
    gemeinsam=''.join(i for i in x if i in y)
    muss(bool(gemeinsam) != unabhaengig, 'BIND braucht gemeinsame Achsen, PROD getrennte Achsen')
    neu=''.join(i for i in y if i not in x)
    rechts={}
    for q in b.zellen:
        rechts.setdefault(proj(q,y,gemeinsam),[]).append(q)
    treffer=set()
    l,r=set(a.zellen),set(b.zellen)
    for p in a.zellen:
        for q in rechts.get(proj(p,x,gemeinsam),()):
            treffer.add(p+proj(q,y,neu))
            l.discard(p)
            r.discard(q)
    return Verbund(Form(x+neu,frozenset(treffer)),x,y,frozenset(l),frozenset(r))

def trennen(v):
    muss(isinstance(v,Verbund) and isinstance(v.form,Form),'Verbund mit Herkunft erwartet')
    x,y=achsen(v.a),achsen(v.b)
    s=v.form.achsen
    muss(s==x+''.join(i for i in y if i not in x),'Falscher Rahmen im Verbund')
    def seite(t,r):
        muss(type(r) is frozenset,'Ungültiger Rest')
        return Form(t,frozenset(proj(p,s,t) for p in v.form.zellen)|r)
    a,b=seite(x,v.links),seite(y,v.rechts)
    muss(binden(a,b,not set(x).intersection(y))==v,'Verbund ist nicht durch vollständige Bindung entstanden')
    return a,b

@dataclass(frozen=True)
class Zaehlung:
    achsen: str
    einfach: frozenset
    doppelt: frozenset

def zaehlen(a,b):
    if isinstance(a,Form) and isinstance(b,Form):
        muss(a.achsen==b.achsen,'Zählen braucht denselben Achsenrahmen')
        return Zaehlung(a.achsen,a.zellen ^ b.zellen,a.zellen & b.zellen)
    a,b=zahl(a),zahl(b)
    muss(a in (0,1) and b in (0,1),'Belegungen müssen 0 oder 1 sein')
    return a+b

def zweite(a,m):
    if isinstance(a,Form) and isinstance(m,Zaehlung):
        muss(m.achsen==a.achsen and isinstance(m.einfach,frozenset) and isinstance(m.doppelt,frozenset),'Ungültige Zählung')
        b=Form(a.achsen,(m.einfach-a.zellen)|m.doppelt)
        muss(zaehlen(a,b)==m,'Zählung und Bezug passen nicht zusammen')
        return b
    a,m=zahl(a),zahl(m)
    muss(a in (0,1) and m-a in (0,1),'Ungültiger Rückwert')
    return m-a

def zahl(x):
    muss(type(x) in (int,Q),'Exakte Zahl erwartet')
    return Q(x)

@dataclass(frozen=True)
class Wuerfel:
    n: int
    gesamt: int
    kern: int
    flaechenmitten: int
    kanten: int
    ecken: int
    sonderfall: int
    schale: int
    aussen: int

def wuerfel(n):
    n=zahl(n)
    muss(n.denominator==1 and n>=0,'Nichtnegative ganze Seitenzahl erwartet')
    n=int(n)
    k=max(n-2,0)
    return Wuerfel(n,n**3,k**3,6*k*k,12*k,8 if n>=2 else 0,int(n==1),
                   n**3-k**3,6*n*n)

def linear(n,p):
    muss(type(n) is int and n>0 and type(p) is tuple and len(p)==3 and
         all(type(t) is int and 0<=t<n for t in p),'Würfeladresse außerhalb des Bereichs')
    x,y,z=p
    return x+n*(y+n*z)

def raum(n,j):
    muss(type(n) is int and n>0 and type(j) is int and 0<=j<n**3,'Index außerhalb des Würfels')
    r,x=divmod(j,n)
    z,y=divmod(r,n)
    return (x,y,z)

def paar(v):
    muss(type(v) is tuple and len(v)==2,'Wertepaar erwartet')
    return v

def ganzzahl(v):
    q=zahl(v)
    muss(q.denominator==1,'Ganzzahl erwartet')
    return int(q)

def operation(op,x):
    if op=='=':return x
    if op in ('<1','<2'):return paar(x)[int(op[1])-1]
    if op=='TRENN':return trennen(x)
    if op=='FORM':
        muss(isinstance(x,Verbund),'FORM benötigt einen Verbund')
        return x.form
    if op=='W':return wuerfel(x)
    if op in ('N','KERN','SCHALE','HAUT'):
        muss(isinstance(x,Wuerfel) and wuerfel(x.n)==x,'Würfelzerlegung erwartet')
        return Q({'N':x.gesamt,'KERN':x.kern,'SCHALE':x.schale,'HAUT':x.aussen}[op])
    if ganz(op):return Q(int(op))
    a,b=paar(x)
    if op=='PUNKT':
        u,v=paar(a)
        return tuple(ganzzahl(k) for k in (u,v,b))
    if op=='INDEX':return Q(linear(ganzzahl(a),b))
    if op=='RAUM':return raum(ganzzahl(a),ganzzahl(b))
    if op in ('BIND','PROD'):return binden(a,b,op=='PROD')
    if op=='ZAEHL':return zaehlen(a,b)
    if op=='ZWEITE':return zweite(a,b)
    if op=='WECHSEL':
        muss(isinstance(a,Form),'Form für den Wechsel erwartet')
        return a.wechsel(b)
    if op in ('UNION','SCHNITT'):
        muss(isinstance(a,Form) and isinstance(b,Form) and a.achsen==b.achsen,'Gleicher Rahmen erforderlich')
        return Form(a.achsen,a.zellen|b.zellen if op=='UNION' else a.zellen&b.zellen)
    a,b=zahl(a),zahl(b)
    if op=='+':return a+b
    if op=='−':return a-b
    if op=='×':return a*b
    if op=='÷':
        muss(b!=0,'Division durch null')
        return a/b
    raise ValueError('Unbekannter Operator')

# Technische Schreibweise der Grundalgebra mit typgeprüften Laufzeitoperationen.
eins=dict(trennen='TRENN',form='FORM',wuerfel='W',anzahl='N',kern='KERN',schale='SCHALE',
          aussen='HAUT',links='<1',rechts='<2')
zwei=dict(binden='BIND',produkt='PROD',zaehlen='ZAEHL',zweite='ZWEITE',vereinigen='UNION',
          schnitt='SCHNITT',wechsel='WECHSEL',linear='INDEX',raum='RAUM',plus='+',minus='−',mal='×',teilen='÷')
codes=('=','<1','<2','&','>','+','−','×','÷','BIND','TRENN','PROD','FORM','ZAEHL',
       'ZWEITE','UNION','SCHNITT','WECHSEL','W','N','KERN','SCHALE','HAUT','PUNKT','INDEX','RAUM')
def ganz(t):
    return bool(re.fullmatch(r'0|-?[1-9][0-9]{0,255}',t))

def lesesatz(k):
    if isinstance(k,ast.Name) and k.id in ('A','B','E'):
        return [{'A':'<1','B':'<2','E':'='}[k.id]]
    if isinstance(k,ast.Constant) and type(k.value) is int:
        return [str(k.value)]
    if isinstance(k,ast.UnaryOp) and isinstance(k.op,ast.USub) and isinstance(k.operand,ast.Constant) and type(k.operand.value) is int:
        return [str(-k.operand.value)]
    if isinstance(k,ast.Call) and isinstance(k.func,ast.Name) and not k.keywords:
        f=k.func.id
        if f=='punkt' and len(k.args)==3:
            return lesesatz(k.args[0])+lesesatz(k.args[1])+['&']+lesesatz(k.args[2])+['&','PUNKT','>']
        if f in eins and len(k.args)==1:return lesesatz(k.args[0])+[eins[f],'>']
        if f in (*zwei,'paar') and len(k.args)==2:
            w=lesesatz(k.args[0])+lesesatz(k.args[1])+['&']
            return w if f=='paar' else w+[zwei[f],'>']
    raise ValueError('Unbekannter Ausdruck oder falsche Zahl von Argumenten')

@lru_cache(maxsize=256)
def uebersetze(text):
    muss(type(text) is str and 0<len(text)<=16384,'Leerer oder zu langer Ausdruck')
    text=text.strip()
    if '(' in text or text in ('A','B','E'):
        muss(re.fullmatch(r'[A-Za-z0-9_(), \t\n-]+',text),'Nicht zugelassene Zeichen')
        try:tokens=lesesatz(ast.parse(text,mode='eval').body)
        except (SyntaxError,RecursionError) as exc:raise ValueError('Ungültige Klammerung') from exc
    else:tokens=text.split()
    stack=[]
    for t in tokens:
        if t in ('&','>'):
            muss(len(stack)>=2,'Fehlender Zweig')
            h=1+max(stack.pop(),stack.pop())
            muss(h<=128,'Ausdruck zu tief')
            stack.append(h)
        else:
            muss(t in codes or ganz(t),'Unbekanntes Zeichen '+t)
            stack.append(0)
    muss(len(stack)==1 and len(tokens)<=4096,'Kein einzelner vollständiger Ausdruck')
    aus=' '.join(tokens)
    muss(len(aus)<=16384,'Wort zu lang')
    return aus

def wort(text):
    """Eindeutiger V2-Bytestrom. Achtung, kein Bitstrom der Alpha 0.1.0."""
    out=bytearray(b'HQ2')
    for t in uebersetze(text).split():
        if t in codes:out.append(1+codes.index(t))
        else:
            b=t.encode('ascii')
            out+=bytes([0])+len(b).to_bytes(2,'big')+b
    return bytes(out[:3]+len(out[3:]).to_bytes(2,'big')+out[3:])

def lies(raw):
    muss(type(raw) is bytes and len(raw)>=5 and raw[:3]==b'HQ2' and
         int.from_bytes(raw[3:5],'big')==len(raw)-5,'Fehlerhafter Wortkopf oder falsche Länge')
    i=5
    t=[]
    while i<len(raw):
        c=raw[i];i+=1
        if c==0:
            muss(i+2<=len(raw),'Fehlende Zahllänge')
            n=int.from_bytes(raw[i:i+2],'big');i+=2
            muss(0<n<=257 and i+n<=len(raw),'Abgeschnittene Zahl')
            v=raw[i:i+n].decode('ascii');i+=n
            muss(ganz(v),'Nichtkanonische Zahl')
            t.append(v)
        else:
            muss(c<=len(codes),'Unbekannter Code')
            t.append(codes[c-1])
    return uebersetze(' '.join(t))

def lauf(text,eingabe=None):
    if type(text) is bytes:text=lies(text)
    stack=[]
    for t in uebersetze(text).split():
        if t in ('&','>'):
            g,f=stack.pop(),stack.pop()
            if t=='&':stack.append(lambda v,f=f,g=g:(f(v),g(v)))
            else:stack.append(lambda v,f=f,g=g:g(f(v)))
        else:stack.append(lambda v,t=t:operation(t,v))
    return stack[0](eingabe)

def beispiel():
    return Form.aus('XY',(1,1)),Form.aus('XZ',(1,1))

if __name__=='__main__':
    s=' '.join(sys.argv[1:]) if len(sys.argv)>1 else 'trennen(binden(A,B))'
    p=beispiel()
    try:
        ergebnis=lauf(wort(s),p)
        print('Ausdruck',s)
        print('Maschinenschrift',uebersetze(s))
        print('V2-Bytes',wort(s).hex())
        print('Ergebnis',ergebnis if ergebnis!=p else 'beide Quadrate exakt zurück')
    except ValueError as fehler:raise SystemExit(str(fehler))
