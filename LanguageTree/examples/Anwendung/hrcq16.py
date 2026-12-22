"""Lossless M48 reading packets for one 4×2×2 block. Standard library only.

Class identifiers are the original 008 values. The six phases run from the
known start through update 5. The side field is local to these observations.
A route records earlier ordered observer groups, not a proof of provenance.
"""
from __future__ import annotations
from array import array
from bisect import bisect_left
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from struct import Struct
from typing import NamedTuple
import json
import re
import sys

VERSION = 'HRCQ-016.1'
READERS = tuple(f'S{i:02}' for i in range(24)) + tuple(f'M{i:02}' for i in range(1,49))
_N = 65536
_SOURCE = 'a2f4476e944c68dac3311e3b126de6d1a200e39382322b23c999149c80c76979'
_SIX = Struct('<6H')
Group = tuple[str,...]
Values = tuple[tuple[int,...],...]

class Packet(NamedTuple):
    v: str
    readers: Group
    values: Values
    side: str
    route: tuple[Group,...] = ()

def _check(ok, msg):
    if not ok:
        raise ValueError(msg)

def _word(start):
    if type(start) is int and 0 <= start < _N:
        return start
    if type(start) is str and re.fullmatch('[0-9A-Fa-f]{4}',start):
        return int(start,16)
    raise ValueError('Expected a 16-bit start or four hexadecimal digits')

def _group(readers):
    _check(type(readers) in (tuple,list) and 1 <= len(readers) <= 72,
           'Expected an ordered group of at least one observer')
    _check(all(type(k) is str and k in READERS for k in readers) and len(set(readers)) == len(readers),
           'Unknown or duplicate observer')
    return tuple(readers)

def _values(readers,values):
    _check(type(values) in (tuple,list) and len(values) == len(readers),
           'Expected one six-phase row per observer')
    _check(all(type(row) in (tuple,list) and len(row)==6 and
               all(type(x) is int and 0 <= x < _N for x in row) for row in values),
           'Expected six unsigned 16-bit class identifiers per row')
    return tuple(map(tuple,values))

def _advance(x):
    return ((x >> 4) ^ ((x & 4095) << 4) ^ ((x & 0xCCCC) >> 2) ^
            ((x & 0x3333) << 2) ^ ((x & 0xAAAA) >> 1) ^ ((x & 0x5555) << 1))

@lru_cache(maxsize=1)
def _load():
    b=Path(__file__).with_name('Klassen.bin').read_bytes()
    _check(len(b)==2*_N*len(READERS) and sha256(b).hexdigest()==_SOURCE,
           'Unexpected 008 class table')
    a=array('H')
    a.frombytes(b)
    if sys.byteorder!='little':
        a.byteswap()
    cols={k:a[i*_N:(i+1)*_N] for i,k in enumerate(READERS)}
    step=array('H',map(_advance,range(_N)))
    phases=[array('H',range(_N)),step]
    for _ in range(4):
        phases.append(array('H',(step[x] for x in phases[-1])))
    return cols,phases

def _observe(x,keys):
    cols,phases=_load()
    points=tuple(q[x] for q in phases)
    return tuple(tuple(cols[k][y] for y in points) for k in keys)

def observe(start,readers):
    """Return one row of six archived class identifiers for each reader."""
    return _observe(_word(start),_group(readers))

@lru_cache(maxsize=8)
def _column(k):
    cols,phases=_load()
    v=cols[k]
    return tuple(_SIX.pack(v[a],v[b],v[c],v[d],v[e],v[f]) for a,b,c,d,e,f in zip(*phases))

@lru_cache(maxsize=4)
def _index(keys):
    # Limit the index width. Additional observers are checked against the
    # already narrowed group. They are never omitted from the final match.
    groups={}
    for x,rows in enumerate(zip(*map(_column,keys))):
        groups.setdefault(b''.join(rows),[]).append(x)
    return groups

def _starts(keys,values):
    packed=b''.join(_SIX.pack(*r) for r in values[:4])
    found=_index(keys[:4]).get(packed,())
    if len(keys) <= 4:
        return found
    return [x for x in found if _observe(x,keys[4:])==values[4:]]

def candidates(readers,values):
    """List compatible starts in numeric order. Empty means inconsistent."""
    keys=_group(readers)
    values=_values(keys,values)
    return tuple(f'{x:04X}' for x in _starts(keys,values))

def pack(start,readers):
    """Encode the actual start before the observations lose distinctions."""
    x=_word(start)
    keys=_group(readers)
    values=_observe(x,keys)
    found=_starts(keys,values)
    b=(len(found)-1).bit_length()
    rank=bisect_left(found,x)
    _check(rank<len(found) and found[rank]==x,'Failed to locate the source')
    return Packet(VERSION,keys,values,format(rank,f'0{b}b') if b else '')

def from_readings(readers,values,side=''):
    """Build a packet from measured rows. No start is assumed or substituted."""
    keys=_group(readers)
    p=Packet(VERSION,keys,_values(keys,values),side)
    unpack(p)
    return p

def unpack(p):
    """Return the canonical starting word, including leading zeroes."""
    _check(type(p) is Packet and type(p.v) is str and p.v==VERSION,'Unexpected packet version or type')
    _check(type(p.readers) is tuple and type(p.values) is tuple and all(type(r) is tuple for r in p.values),
           'Noncanonical readings')
    _check(type(p.route) is tuple and all(type(g) is tuple and _group(g) for g in p.route),
           'Invalid route')
    keys=_group(p.readers)
    found=_starts(keys,_values(keys,p.values))
    _check(found,'Incompatible observations')
    _check(type(p.side) is str and len(p.side)==(len(found)-1).bit_length() and
           not set(p.side)-set('01'),'Wrong side width or digits')
    idx=int('0'+p.side,2)
    _check(idx<len(found),'Unassigned rank')
    return f'{found[idx]:04X}'

def reencode(p,readers,*,remember=True):
    """Convert after recovery. remember=False drops the entire earlier route."""
    _check(type(remember) is bool,'Expected a Boolean route option')
    q=pack(unpack(p),readers)
    return q._replace(route=p.route+(p.readers,)) if remember else q

def undo(p):
    """Recreate the preceding packet using the recorded observer group."""
    x=unpack(p)
    _check(p.route,'No earlier observer group recorded')
    return pack(x,p.route[-1])._replace(route=p.route[:-1])

def to_json(p):
    unpack(p)
    return json.dumps(p._asdict(),separators=(',',':'))

def from_json(text):
    def pairs(items):
        o=dict(items)
        _check(len(o)==len(items),'Duplicate key')
        return o
    _check(type(text) is str,'Expected JSON text')
    o=json.loads(text,object_pairs_hook=pairs)
    _check(type(o) is dict and set(o)==set(Packet._fields),'Expected exactly the five packet fields')
    keys=_group(o['readers'])
    _check(type(o['route']) is list,'Invalid route')
    p=Packet(o['v'],keys,_values(keys,o['values']),o['side'],tuple(map(_group,o['route'])))
    unpack(p)
    return p
