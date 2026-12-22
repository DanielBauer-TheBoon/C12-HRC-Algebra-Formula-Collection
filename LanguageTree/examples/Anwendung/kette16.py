"""Recover a 015 packet after its end word has become a 016 starting block."""
from typing import NamedTuple
from functools import lru_cache
from bisect import bisect_right
if __package__:
    from . import hrcq15 as old,hrcq16 as new
else:
    import hrcq15 as old,hrcq16 as new
VERSION='HRCQ-015.1+016.1'
class Joined(NamedTuple):
    v:str
    readers:tuple
    values:tuple
    mode:str
    side:str
@lru_cache(maxsize=1)
def _legal():
    return [f'{x:04X}' for x in range(65536) if old.base.anker(x)==0]
@lru_cache(maxsize=3)
def _classes(keys):
    d={}
    for x in _legal():d.setdefault(new.observe(x,keys),[]).append(x)
    return d
@lru_cache(maxsize=12288)
def _plan(keys,obs,mode):
    if mode not in old.MODES:raise ValueError('Unknown 015 mode')
    candidates=tuple(_classes(keys).get(obs,()))
    if not candidates:raise ValueError('No D4 origin fits this observation')
    offsets=[0]
    for w in candidates:offsets.append(offsets[-1]+old.count(w,mode))
    return candidates,offsets
def pack(p,readers):
    old.unpack(p)
    keys=new._group(readers);obs=new.observe(p.end,keys)
    words,off=_plan(keys,obs,p.mode)
    r=off[words.index(p.end)]+int('0'+p.side,2)
    b=(off[-1]-1).bit_length()
    return Joined(VERSION,keys,obs,p.mode,format(r,f'0{b}b')if b else '')
def unpack(q):
    if type(q)!=Joined or q.v!=VERSION or type(q.readers)!=tuple or type(q.values)!=tuple or any(type(row)!=tuple for row in q.values):
        raise ValueError('Expected canonical combined packet')
    new._values(new._group(q.readers),q.values)
    words,off=_plan(q.readers,q.values,q.mode)
    if type(q.side)!=str or len(q.side)!=(off[-1]-1).bit_length()or set(q.side)-set('01'):
        raise ValueError('Invalid side field')
    r=int('0'+q.side,2)
    if r>=off[-1]:raise ValueError('Unassigned rank')
    i=bisect_right(off,r)-1
    return old.at(words[i],r-off[i],q.mode)
