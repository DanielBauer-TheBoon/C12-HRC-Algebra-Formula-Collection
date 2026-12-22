"""Shortened extended Hamming code, data width and word boundaries given.
Labels 1..n-1 in order, then 0. No promise outside 2*errors+erasures < 4.
"""
from functools import lru_cache
from itertools import product

@lru_cache(maxsize=256)
def layout(width):
    if type(width)!=int or width<0:
        raise ValueError('Expected unsigned width')
    if not width:return (),()
    r=2
    while (1<<r)<width+r+1:r+=1
    n=width+r+1
    return tuple(range(1,n))+(0,),tuple(i-1 for i in range(1,n) if i&(i-1))

def check(word):
    s=t=0
    for i,c in enumerate(word):
        if c=='1':
            s^=(i+1)%len(word)
            t^=1
    return s,t

def protect(bits):
    if type(bits)!=str or set(bits)-set('01'):raise ValueError('Not binary')
    if not bits:return ''
    labels,data=layout(len(bits))
    w=['0']*len(labels)
    for i,c in zip(data,bits,strict=True):w[i]=c
    s,_=check(w)
    while s:
        j=s&-s
        w[j-1]='1'
        s-=j
    w[-1]=str(w.count('1')%2)
    return ''.join(w)

def damage(word, flips=(), gaps=()):
    if len(set(flips)|set(gaps))!=len(flips)+len(gaps):raise ValueError('Overlapping positions')
    out=list(word)
    for i in (*gaps,*flips):
        if type(i)!=int or not 0<=i<len(word):raise ValueError('Unknown position')
        out[i]='?' if i in gaps else str(1-int(out[i]))
    return ''.join(out)

def candidates(received,width,errors=1):
    """Also permit explicit ambiguity tests at the distance-four boundary."""
    labels,data=layout(width)
    if type(received)!=str or len(received)!=len(labels) or set(received)-set('01?'):
        raise ValueError('Bad packet or length')
    gaps=[i for i,c in enumerate(received) if c=='?']
    if type(errors)!=int or errors not in (0,1,2) or 2*errors+len(gaps)>4:
        raise ValueError('Outside bounded search')
    out=set()
    n=len(labels)
    for repl in product('01',repeat=len(gaps)):
        x=list(received)
        for i,c in zip(gaps,repl):x[i]=c
        s,p=check(x)
        if p:
            sets=[((s-1)%n,)] if errors and s<n else []
        elif not s:
            sets=[()]
        else:
            sets=[]
            if errors==2:
                for i,l in enumerate(labels):
                    other=l^s
                    if other<n and i<(other-1)%n:sets.append((i,(other-1)%n))
        for flips in sets:
            if any(i in gaps for i in flips):continue
            y=damage(x,flips)
            message=''.join(y[i] for i in data)
            if protect(message)!=y:raise ArithmeticError('Bad syndrome')
            out.add(message)
    return tuple(sorted(out))

def restore(received,width,errors=1):
    if type(received)!=str or type(errors)!=int or errors not in (0,1) or 2*errors+received.count('?')>=4:
        raise ValueError('No uniform correction guarantee')
    out=candidates(received,width,errors)
    if len(out)!=1:raise ValueError('No unique fit')
    return out[0]

def send_text(s):
    """One protected word per UTF-8 byte. Preserve order and byte count."""
    return tuple(protect(f'{b:08b}') for b in s.encode('utf-8'))

def read_text(words,count):
    if type(count)!=int or len(words)!=count:raise ValueError('Unexpected packet count')
    return bytes(int(restore(w,8),2) for w in words).decode('utf-8')
