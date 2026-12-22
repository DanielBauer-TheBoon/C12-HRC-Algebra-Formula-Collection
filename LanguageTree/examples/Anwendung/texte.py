"""Small versioned notation packs. The four packet fields are authoritative."""
import json,re,unicodedata as u
from pathlib import Path
if __package__:
    from . import hrcq15 as api
else:
    import hrcq15 as api
BASE=Path(__file__).resolve().parent
def check(ok):
    if not ok:raise ValueError('Unknown or noncanonical notation')
def read(path):
    def pairs(a):
        check(len(dict(a))==len(a));return dict(a)
    return json.loads(Path(path).read_text(encoding='utf-8'),object_pairs_hook=pairs)

def register(rows,existing=None):
    """Add a list of packs without changing the existing mapping."""
    bank=dict(existing or {})
    check(type(rows)==list)
    for r in rows:
        check(type(r)==dict and set(r)=={'id','version','name','dir','modes','end','side'})
        check(type(r['id'])==str and re.fullmatch(r'[a-z][a-z0-9-]*(\.[a-z][a-z0-9-]*)+',r['id']))
        check(type(r['version'])==int and r['version']>0 and r['dir'] in ('ltr','rtl'))
        check(type(r['modes'])==list and len(r['modes'])==6)
        for label in [r['name'],r['end'],r['side'],*r['modes']]:
            check(type(label)==str and 1<=len(label)<=96 and label.strip()==label and
                  u.normalize('NFC',label)==label and all(c.isprintable()and c not in '·=' for c in label))
        check(len(set([*r['modes'],r['end'],r['side']]))==8)
        key=r['id']+'@'+str(r['version'])
        check(key not in bank)
        bank[key]={**r,'modes':list(r['modes'])}
    return bank
PACKS=register(read(BASE/'Sprachen.json'))
def render(p,key='core.en@1',bank=PACKS):
    check(key in bank)
    a=bank[key];h=api.unpack(p)
    mode=a['modes'][api.MODES.index(p.mode)]
    return ' · '.join((p.v,key,mode+' = '+api.expression(h),a['end']+' = '+p.end,a['side']+' = '+(p.side or '–')))
def parse(text,bank=PACKS):
    check(type(text)==str)
    v,k,s,e,b=text.split(' · ')
    check(k in bank)
    a=bank[k]
    label,expr=s.split(' = ')
    mode=api.MODES[a['modes'].index(label)]
    end=e.split(' = ')[-1];side=b.split(' = ')[-1]
    packet=api.Packet(v,mode,end,'' if side=='–' else side)
    check(render(packet,k,bank)==text)
    return packet
def translate(text,key,bank=PACKS):
    return render(parse(text,bank),key,bank)
