"""Kubische Teilkomplexe von W16. Standardbibliothek ab Python 3.10.

Achse 0 ist die schnellste Achse. Gerade Doppelkoordinaten bezeichnen
Ecken, ungerade offene Einheitsintervalle. d=0 dient als Schnittziel.
"""
from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache


def _check(i, stop):
    if type(i) is not int or not 0 <= i < stop:
        raise ValueError(f"{i!r} außerhalb 0..{stop-1}")
    return i


def address(u):
    _check(len(u), 4)
    return sum(_check(t,31)*31**i for i,t in enumerate(u))


def coords(d, j):
    _check(d, 4)
    _check(j, 31**d)
    return tuple((j//31**i) % 31 for i in range(d))


@lru_cache(None)
def _masks(d):
    _check(d,4)
    n = 31**d
    dims = [bytearray((n+7)//8) for _ in range(d+1)]
    odd = [bytearray((n+7)//8) for _ in range(d)]
    for j in range(n):
        pos, b = divmod(j,8)
        k = 0
        for i,u in enumerate(coords(d,j)):
            if u%2:
                odd[i][pos] |= 1<<b
                k += 1
        dims[k][pos] |= 1<<b
    return (tuple(int.from_bytes(m,'little') for m in dims),
            tuple(int.from_bytes(m,'little') for m in odd))


def _close(d,bits):
    # Pro Achse alle offenen Intervalle um beide Endpunkte ergänzen.
    for i,odd in enumerate(_masks(d)[1]):
        t = bits & odd
        bits |= (t >> (31**i)) | (t << (31**i))
    return bits


def _up(d,bits):
    # Alle Oberzellen eines Teilbestandes, mit blockierter Randüberquerung.
    for i,odd in enumerate(_masks(d)[1]):
        t = bits & ~odd
        bits |= ((t >> (31**i)) | (t << (31**i))) & odd
    return bits


def _ids(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length()-1
        bits ^= low


def boundary(d, chain):
    """Orientierter Z-Rand. Eingabe und Ausgabe als Adresse -> Koeffizient."""
    _check(d,4)
    out = defaultdict(int)
    for j,c in chain.items():
        if type(c) is not int:
            raise ValueError("Ganzzahlige Kettenkoeffizienten erforderlich")
        for i,u in enumerate(coords(d,j)):
            if u%2:
                out[j-31**i] -= c
                out[j+31**i] += c
                c = -c
    return {j:c for j,c in out.items() if c}


@dataclass(frozen=True)
class Complex:
    d: int
    bits: int = 0

    def __post_init__(self):
        _check(self.d,4)
        b = self.bits
        if type(b) is not int or b<0 or b.bit_length()>31**self.d:
            raise ValueError("Ungültiges Maskenwort")
        if _close(self.d,b) != b:
            raise ValueError("Fehlende Randzelle")

    @classmethod
    def from_cells(cls,d,cells):
        _check(d,4)
        b = 0
        for u in cells:
            if len(u) != d:
                raise ValueError("Falsche Raumdimension")
            b |= 1 << address(u)
        return cls(d,_close(d,b))

    @classmethod
    def full(cls,d):
        return cls(d,(1<<(31**_check(d,4)))-1)

    @property
    def masks(self):
        return tuple(self.bits & m for m in _masks(self.d)[0])

    @property
    def counts(self):
        return tuple(m.bit_count() for m in self.masks)

    def cells(self,k):
        return tuple(coords(self.d,j) for j in _ids(self.masks[_check(k,self.d+1)]))

    def chain(self,k):
        return {j:1 for j in _ids(self.masks[_check(k,self.d+1)])}

    def code(self):
        width = (31**self.d + 3)//4
        return f"K{self.d}:{self.bits:0{width}x}"

    @classmethod
    def parse(cls,s):
        if not isinstance(s,str) or s[:3] not in ('K0:','K1:','K2:','K3:'):
            raise ValueError("Fehlende Dimensionskennung")
        d = int(s[1])
        if len(s)!=3+(31**d + 3)//4:
            raise ValueError("Falsche Wortlänge")
        out = cls(d,int(s[3:],16))
        if s != out.code():
            raise ValueError("Nichtkanonische Darstellung")
        return out

    def _same(self,other):
        if not isinstance(other,Complex) or self.d!=other.d:
            raise ValueError("Verschiedene Trägerdimensionen")

    def __or__(self,other):
        self._same(other)
        return Complex(self.d,self.bits|other.bits)

    def __and__(self,other):
        self._same(other)
        return Complex(self.d,self.bits&other.bits)

    def difference(self,other,*,rule):
        self._same(other)
        if rule == 'close':
            return Complex(self.d,_close(self.d,self.bits & ~other.bits))
        if rule == 'strict':
            return Complex(self.d,self.bits & ~_up(self.d,other.bits))
        raise ValueError("Regel 'close' oder 'strict' angeben")

    def slices(self,axis):
        """Alle 31 Schichten, gerade an Ecken, ungerade im offenen Intervall."""
        _check(axis,self.d)
        stride = 31**axis
        mask = (1<<stride)-1
        values = [0]*31
        for h in range(31**(self.d-1-axis)):
            for u in range(31):
                part = (self.bits >> ((h*31+u)*stride)) & mask
                values[u] |= part << (h*stride)
        return tuple(Complex(self.d-1,b) for b in values)

    def cut(self,axis,u):
        return self.slices(axis)[_check(u,31)]

    @classmethod
    def stack(cls,axis,layers):
        """Verlustfreier Schichtaufbau. Ungültige Nachbarschaften zurückweisen."""
        if len(layers)!=31:
            raise ValueError("Genau 31 Schichten erwartet")
        d = layers[0].d+1
        _check(d,4)
        _check(axis,d)
        for layer in layers:
            layers[0]._same(layer)
        stride = 31**axis
        mask = (1<<stride)-1
        b = 0
        for u,layer in enumerate(layers):
            for h in range(31**(d-1-axis)):
                part = (layer.bits >> (h*stride)) & mask
                b |= part << ((h*31+u)*stride)
        return cls(d,b)

    def extrude(self,lo,hi,axis=None):
        """Kartesisches Produkt mit geschlossenem Intervall, Grenzen doppelt."""
        if axis is None:
            axis = self.d
        if _check(lo,31)>_check(hi,31) or lo%2 or hi%2:
            raise ValueError("Geordnete gerade Intervallgrenzen erwartet")
        empty = Complex(self.d)
        return Complex.stack(axis,[self if lo<=u<=hi else empty for u in range(31)])
