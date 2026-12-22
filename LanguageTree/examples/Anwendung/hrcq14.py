"""HRC-Q 014 demonstration. Pure Python 3.10+ and the adjacent Plaene.json."""
from __future__ import annotations
from functools import lru_cache
from pathlib import Path
from dataclasses import dataclass
from itertools import combinations
import argparse, json, re

_DB=json.loads(Path(__file__).with_name('Plaene.json').read_text(encoding='utf-8'))
FAMILIEN=tuple(_DB['families'])
D4=tuple(_DB['d4'])
KOPPLUNGEN=tuple(_DB['pairs'])

def _zahl(x,hi=16):
    if type(x)!=int or not 0<=x<=hi:
        raise ValueError(f'Ganze Zahl zwischen 0 und {hi} erforderlich')
    return x

def _lesen(y):
    """Integer, four hex digits, or sixteen digits 0/1/? with gaps."""
    if type(y)==int:return _zahl(y,65535),65535
    if isinstance(y,str):
        y=y.strip()
        if re.fullmatch('[0-9A-Fa-f]{4}',y):return int(y,16),65535
        if re.fullmatch('[01?]{16}',y):
            return int(y.replace('?','0'),2),int(''.join('0' if c=='?'else '1' for c in y),2)
    raise ValueError('Vier Hexziffern oder 16 Stellen mit 0, 1, ? erwartet')

def _status(x):
    return 'EINDEUTIG' if len(x)==1 else 'OFFEN' if x else 'UNVEREINBAR'

def _hex(x):
    return f'{x:04X}'

def gruppen(*ids,art='ODER'):
    """Allowed words for alternative or simultaneous family constraints."""
    if not ids or not all(k in FAMILIEN for k in ids) or art not in ('UND','ODER'):
        raise ValueError('Bekannte Familien und UND oder ODER erforderlich')
    op=set.intersection if art=='UND' else set.union
    w=sorted(op(*(set(_DB['families'][k][2]) for k in ids)))
    d=min(((x^y).bit_count()for x,y in combinations(w,2)),default=None)
    return {'woerter':tuple(map(_hex,w)),'abstand':d,'status':_status(w),
            'korrektur_bis':(d-1)//2 if d else (16 if w else None)}

@dataclass(frozen=True)
class Marke:
    plan:str
    h:int
    bits:str

@lru_cache(maxsize=2)
def _basis(klein):
    names=D4 if klein else FAMILIEN
    states=tuple((f,x) for f in names for x in _DB['families'][f][2])
    w=sorted({x for _,x in states})
    return states,{x:i for i,x in enumerate(w)}

@lru_cache(maxsize=90)
def _plan(plan,h):
    if plan not in ('U','U+','D4','D4+','NAME'):raise ValueError('Plan U, U+, D4, D4+ oder NAME erwartet')
    _zahl(h)
    states,idx=_basis(plan.startswith('D4'))
    if plan=='NAME':
        b=4 if h<3 else 5 if h<8 else 6
        codes=tuple(_DB['prefix'][f][:b]for f,_ in states)
    else:
        b,p=_DB['codes'][plan][h]
        codes=tuple(format(p[i if plan.endswith('+') else idx[x]],f'0{b}b') if b else '' for i,(_,x) in enumerate(states))
    return states,codes,b

def bedarf(plan,fehler=1,luecken=0):
    """Minimum protected bit width for the selected recovery target."""
    return _plan(plan,min(16,2*_zahl(fehler)+_zahl(luecken)))[2]

def sichern(plan,wort,fehler=1,luecken=0,familie=None):
    """Run on the uncorrupted original. Store the returned marker separately."""
    h=min(16,2*_zahl(fehler)+_zahl(luecken))
    w,m=_lesen(wort)
    if m!=65535:raise ValueError('Lücken im Original')
    states,codes,_=_plan(plan,h)
    if (plan.endswith('+') or plan=='NAME') and familie is None:
        raise ValueError('Ursprüngliche Familie angeben')
    for i,(k,x) in enumerate(states):
        if x==w and (familie is None or k==familie):return Marke(plan,h,codes[i])
    raise ValueError('Wort oder Familie passt nicht zum Plan')

def FILL(plan,empfang,fehler=1,marke=None):
    """Read the complete candidate set. Selecting a mode does not imply a stored label."""
    y,m=_lesen(empfang)
    h=min(16,2*_zahl(fehler)+16-m.bit_count())
    if marke is not None:
        if not isinstance(marke,Marke) or marke.plan!=plan:raise ValueError('Fremde Kennung')
        _zahl(marke.h)
        if marke.h<h:raise ValueError('Kennung ist für diese Grenze nicht ausgelegt')
    states,codes,b=_plan(plan,marke.h if marke else h)
    if marke and (not isinstance(marke.bits,str) or len(marke.bits)!=b or marke.bits not in codes):
        raise ValueError('Unzulässige Kennung')
    rows=tuple((k,_hex(x))for i,(k,x)in enumerate(states) if (not marke or marke.bits==codes[i])and ((x^y)&m).bit_count()<=fehler)
    words=tuple(sorted({x for _,x in rows}));names=tuple(sorted({k for k,_ in rows}))
    return {'wortstatus':_status(words),'namensstatus':_status(names),'eintragsstatus':_status(rows),
            'woerter':words,'namen':names,'eintraege':rows,
            'alarm':not any(((int(x,16)^y)&m)==0 for x in words)}

def paar(plan,links,rechts,fehler=1,maske='FFFF'):
    """Total budget on two separately observed blocks. Mask applies on the right."""
    if plan not in KOPPLUNGEN:raise ValueError('Unbekannte Kopplung')
    _zahl(fehler,32)
    l,lm=_lesen(links);r,rm=_lesen(rechts);a,b=_lesen(maske)
    if b!=65535:raise ValueError('Die Messmaske muss vollständig sein')
    def dist(x,y):return ((x^l)&lm).bit_count()+((y^r)&rm&a).bit_count()
    rows=tuple((_hex(x),_hex(y),dist(x,y))for x,y in _DB['pairs'][plan] if dist(x,y)<=fehler)
    return {'status':_status(rows),'links':_status({i for i,_,_ in rows}),
            'rechts':_status({j for _,j,_ in rows}),'paare':rows,'alarm':not any(d==0 for _,_,d in rows)}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('plan',choices=['D4','U','U+','D4+','NAME',*KOPPLUNGEN])
    p.add_argument('empfang');p.add_argument('rechts',nargs='?')
    p.add_argument('-e','--fehler',type=int,default=1)
    p.add_argument('--bits',help='Kennung des intakten Originals für genau die gewählte Schwelle')
    p.add_argument('--maske',help='Rechte Messmaske, vier Hexziffern')
    a=p.parse_args()
    try:
        if a.plan in KOPPLUNGEN:
            if a.rechts is None or a.bits is not None:p.error('Zweites Feld nötig, ohne Kennung')
            z=paar(a.plan,a.empfang,a.rechts,a.fehler,a.maske if a.maske is not None else 'FFFF')
        else:
            if a.rechts is not None or a.maske is not None:p.error('Ein Feld ohne rechte Maske erwartet')
            h=min(16,2*a.fehler+a.empfang.count('?'))
            z=FILL(a.plan,a.empfang,a.fehler,Marke(a.plan,h,a.bits) if a.bits is not None else None)
    except ValueError as ex:p.error(str(ex))
    print(json.dumps(z,ensure_ascii=False,indent=2))

# Positions count from the most significant bit. Check sites are 0, 1, 2, 4 and 8.
NUTZ=(3,5,6,7,9,10,11,12,13,14,15)
def anker(wort):
    w,m=_lesen(wort)
    if m!=65535:raise ValueError('Vollständiges Wort erwartet')
    a=0
    for j in range(16):
        if w & (32768>>j):a^=16+j
    return a

def einbetten(wert):
    """Integer 0..2047 to a 4-digit hexadecimal word with zero syndrome."""
    _zahl(wert,2047)
    w=sum(32768>>j for i,j in enumerate(NUTZ)if wert&(1024>>i))
    a=anker(w)
    w |= sum(32768>>j for j in (1,2,4,8)if a&j)
    return _hex(w|((w.bit_count()%2)<<15))

def rueckweg(wort):
    """Unique under an at-most-one-flip assumption. Any two flips cause rejection."""
    w,m=_lesen(wort)
    if m!=65535:raise ValueError('Vollständiges Wort erwartet')
    a=anker(w)
    if 0<a<16:
        return {'status':'UNVEREINBAR','anker':a,'stelle':None,'wort':None,'wert':None}
    if a:w^=32768>>(a-16)
    n=sum(1024>>i for i,j in enumerate(NUTZ) if w&(32768>>j))
    return {'status':'KORRIGIERT' if a else 'GUELTIG','anker':a,'stelle':a-16 if a else None,'wort':_hex(w),'wert':n}
BASIS=(0x1111,0x2222,0x4444,0x8888,0x000F,0x0033,0x0055,0x00AA,0x0330,0x0550,0x0AA0)
def bauen(auswahl):
    """Integer mask on four full lines and seven squares. Bit 0 is 1111."""
    _zahl(auswahl,2047)
    w=0
    for i,v in enumerate(BASIS):
        if auswahl>>i&1:w^=v
    return _hex(w)

@lru_cache(maxsize=1)
def _index():
    return {bauen(i):i for i in range(2048)}
def zerlegen(wort):
    """Return unique coefficients in BASIS, not the historical construction."""
    w,m=_lesen(wort)
    if m!=65535 or _hex(w) not in _index():raise ValueError('Kein intaktes Wort mit Nullanker')
    return _index()[_hex(w)]

if __name__=='__main__':main()
