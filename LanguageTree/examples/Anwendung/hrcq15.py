"""Lossless shortest-history codec. Depends on the unmodified 014 data, Python 3.10+."""
from __future__ import annotations
from functools import lru_cache, reduce
from itertools import combinations, permutations, product
from bisect import bisect_right
from operator import xor
from typing import NamedTuple
from pathlib import Path
import json,re
if __package__:
    from . import hrcq14 as base
else:
    import hrcq14 as base

VERSION='HRCQ-015.1'
MODES=('set','order','tree','set_id','order_id','tree_id')
F={k:base._DB['families'][k][2]for k in base.D4}
WORDS=tuple(sorted(set().union(*F.values())-{0}))
NAMES={x:tuple(sorted(k for k in F if x in F[k]))for x in WORDS}
class Packet(NamedTuple):
    v:str
    mode:str
    end:str
    side:str
class Step(NamedTuple):
    word:str
    name:str=''
class History(NamedTuple):
    steps:tuple[Step,...]
    group:str=''
def _int(x):
    if type(x)==int and 0<=x<65536:return x
    if type(x)==str and re.fullmatch('[0-9A-Fa-f]{4}',x):return int(x,16)
    raise ValueError('16-bit word required')
def _hex(x):return format(x,'04X')
def _check(end,mode):
    if mode not in MODES:raise ValueError('Unknown mode')
    x=_int(end)
    if base.anker(x)!=0:raise ValueError('End outside the XOR closure')
    return x

@lru_cache(maxsize=2048)
def _sets(x):
    if x==0:return ((),)
    if x in NAMES:return ((x,),)
    v=tuple((a,x^a)for a in WORDS if a<x^a and x^a in NAMES)
    if v:return v
    return tuple((a,b,a^b^x)for a,b in combinations(WORDS,2)if b<a^b^x and a^b^x in NAMES)

# Each combination has its own block of ranks. Order varies first, then
# the associated term names (lexicographically), then the parenthesis.
@lru_cache(maxsize=256)
def _choices(t,mode):
    raw=mode.split('_')[0];named=mode.endswith('_id')
    orders=tuple(permutations(t)) if raw!='set' else (t,)
    groups=('L','R') if raw=='tree' and len(t)==3 else ('',)
    return orders,groups,named

@lru_cache(maxsize=192)
def _plan(x,mode):
    ts=_sets(x);off=[0];offset={}
    raw=mode.split('_')[0];named=mode.endswith('_id')
    for j,t in enumerate(ts):
        size=((1,1,2,6)[len(t)] if raw!='set' else 1)*(2 if raw=='tree' and len(t)==3 else 1)
        if named:
            for a in t:size*=len(NAMES[a])
        offset[t]=j;off.append(off[-1]+size)
    return ts,off,offset
def count(end,mode='order'):return _plan(_check(end,mode),mode)[1][-1]
def bits(end,mode='order'):return (count(end,mode)-1).bit_length()
def _packet(x,mode,r,n):
    if type(r)!=int or not 0<=r<n:raise ValueError('Rank outside the fibre')
    w=(n-1).bit_length()
    return Packet(VERSION,mode,_hex(x),format(r,f'0{w}b') if w else '')
def at(end,rank,mode='order'):
    x=_check(end,mode)
    return _packet(x,mode,rank,_plan(x,mode)[1][-1])
def _unrank(plan,mode,r):
    ts,off,_=plan
    j=bisect_right(off,r)-1;t=ts[j]
    orders,groups,named=_choices(t,mode)
    q,h=divmod(r-off[j],len(groups))
    if not named:return History(tuple(Step(_hex(a))for a in orders[q]),groups[h])
    width=1
    for a in t:width*=len(NAMES[a])
    o,q=divmod(q,width)
    out=[]
    for a in reversed(orders[o]):
        q,label=divmod(q,len(NAMES[a]))
        out.append(Step(_hex(a),NAMES[a][label]))
    return History(tuple(reversed(out)),groups[h])
def _rank(plan,mode,seq,labels,group):
    ts,off,offset=plan;t=tuple(sorted(seq))
    if t not in offset:raise ValueError('Not a shortest D4 derivation')
    j=offset[t];orders,groups,named=_choices(t,mode)
    order=t if mode.startswith('set')else seq
    if group not in groups:raise ValueError('Group must be L/R exactly for a three-term tree')
    r=orders.index(order)
    if named:
        if len(labels)!=len(seq):raise ValueError('One declared family per term required')
        lookup=dict(zip(seq,labels))
        for a in order:r=r*len(NAMES[a])+NAMES[a].index(lookup[a])
    elif labels:raise ValueError('Use an _id mode to keep names')
    return off[j]+len(groups)*r+groups.index(group)
def pack(terms,mode='order',*,names=(),group=''):
    """Save this packet before discarding the history. Set mode deliberately forgets order."""
    if isinstance(terms,(str,bytes)) or isinstance(names,(str,bytes)):raise ValueError('Expected sequences of terms and names')
    seq=tuple(map(_int,terms));labels=tuple(names)
    if len(seq)>3 or any(a not in NAMES for a in seq):raise ValueError('Only shortest nonzero D4 terms accepted')
    x=_check(reduce(xor,seq,0),mode);plan=_plan(x,mode)
    return _packet(x,mode,_rank(plan,mode,seq,labels,group),plan[1][-1])
def unpack(p):
    if not isinstance(p,Packet) or p.v!=VERSION:raise ValueError('Wrong packet version')
    x=_check(p.end,p.mode);plan=_plan(x,p.mode);n=plan[1][-1]
    if _hex(x)!=p.end or type(p.side)!=str or len(p.side)!=(n-1).bit_length() or set(p.side)-set('01'):
        raise ValueError('Noncanonical packet')
    r=int('0'+p.side,2)
    if r>=n:raise ValueError('Unused rank')
    return _unrank(plan,p.mode,r)
def repack(history,mode='order'):
    if not isinstance(history,History) or type(history.steps)!=tuple or mode not in MODES:
        raise ValueError('Expected a History and a known mode')
    if any(not isinstance(s,Step) or type(s.name)!=str for s in history.steps):
        raise ValueError('Expected a family code or the empty string')
    terms=[s.word for s in history.steps]
    names=[s.name for s in history.steps] if mode.endswith('_id') or any(s.name for s in history.steps) else []
    return pack(terms,mode,names=names,group=history.group)
def expression(history):
    z=[(s.name+'/' if s.name else '')+s.word for s in history.steps]
    if not z:return '∅'
    if history.group=='L':z[0]='('+z[0];z[1]+=')'
    if history.group=='R':z[1]='('+z[1];z[2]+=')'
    return ' ⊕ '.join(z)
def from_channel(mode,word,side):
    """Only for the 014 word channel with at most one flip. Side and mode must be intact."""
    r=base.rueckweg(word)
    if r['wort'] is None:raise ValueError('Rejected by 014')
    return unpack(Packet(VERSION,mode,r['wort'],side))
def to_json(p):
    unpack(p)
    return json.dumps(p._asdict(),separators=(',',':'),ensure_ascii=False)
def from_json(s):
    def pairs(v):
        if len(v)!=len(dict(v)):raise ValueError('Duplicate key')
        return dict(v)
    b=json.loads(s,object_pairs_hook=pairs)
    if type(b)!=dict or set(b)!=set(Packet._fields) or any(type(x)!=str for x in b.values()):raise ValueError('Expected four string fields')
    p=Packet(**b);unpack(p);return p

def split_order(p):
    """For an existing set record, keep a separate permutation index."""
    h=unpack(p)
    if p.mode!='order':raise ValueError('A sequence packet is required')
    d=(1,1,2,6)[len(h.steps)]
    set_rank,permutation=divmod(int('0'+p.side,2),d)
    b=(d-1).bit_length()
    return at(p.end,set_rank,'set'),(format(permutation,f'0{b}b') if b else '')
def join_order(set_packet,perm_bits):
    """Reconstruct the joint index without changing the existing set record."""
    h=unpack(set_packet)
    if set_packet.mode!='set':raise ValueError('A set packet is required')
    d=(1,1,2,6)[len(h.steps)]
    if type(perm_bits)!=str or len(perm_bits)!=(d-1).bit_length() or set(perm_bits)-set('01'):
        raise ValueError('Wrong permutation width')
    i=int('0'+perm_bits,2)
    if i>=d:raise ValueError('Unused permutation')
    return at(set_packet.end,int('0'+set_packet.side,2)*d+i,'order')
