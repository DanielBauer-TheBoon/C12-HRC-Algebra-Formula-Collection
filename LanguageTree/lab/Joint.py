"""Simultaneous minima. No stored word table. See Joint.lean and Window.lean.

'early' uses S00 at 2,3 and low M09 at 0,1,2,3. Compute the tag on state 2.
'late' uses S00 at 0,1 and low M09 at 0,1,4,5. Compute the tag on state 0.
Always identify the format. Phase labels must be calibrated before selection.
"""
import json
from collections import Counter
import Direct as D

def advance(w,n):
    for _ in range(n):
        w=D.step(w)
    return w

def six(w,mode='early'):
    if type(w) is not int or not 0<=w<D.N:
        raise ValueError('16-bit input required')
    if mode=='early':
        p,q=advance(w,2),advance(w,3)
        return (D.s00(p),D.s00(q),D.m09(w)&15,D.m09(D.step(w))&15,D.m09(p)&15,D.m09(q)&15),D.tag(p)
    if mode=='late':
        p=D.step(w)
        return (D.s00(w),D.s00(p),D.m09(w)&15,D.m09(p)&15,D.m09(advance(w,4))&15,D.m09(advance(w,5))&15),D.tag(w)
    raise ValueError('Unknown format')

def inverse(record,k,mode='early'):
    if mode not in ('early','late') or type(k) is not int or not 0<=k<4:
        raise ValueError('Invalid format or selector')
    if len(record)!=6 or any(type(x) is not int or not 0<=x<(D.N if i<2 else 16)for i,x in enumerate(record)):
        raise ValueError('Invalid fields')
    s,t,u,v,j,l=record
    if mode=='early':
        u,v,j,l=j,l,u,v
    try:
        # Representatives modulo the simultaneous flip of both middle bits.
        # Slice 2 is observed at slice 0 after four steps (Fourth.low).
        c0=D.LOW[s&15,u]
        f0=D.LOW[t&15,v]
        c2=D.LOW[D.nibble(s,2),j]
        f2=D.LOW[D.nibble(t,2),l]
        within=lambda x:D.canonical(D.within(x))
        c1=f0^within(c0)
        c3=f2^c1^within(c2)
        f1=c0^c2^within(c1)
        c=(c0,c1,c2,c3)
        f=(f0,f1,f2)
        b=[0]*4
        for i in (0,1):
            a=c[i]&4
            bit=(k>>i)&1
            b[i]=bit if a else D.FIXED[c[i],D.nibble(s,i)]
            if not c[i+2]&4:
                b[i+2]=D.FIXED[c[i+2],D.nibble(s,i+2)]
            elif not a:
                b[i+2]=bit
            else:
                jbit=D.FIXED[f[i+1],D.nibble(t,i+1)]
                b[i+2]=jbit^b[i]^((D.within(c[i+1])>>1)&1)
    except KeyError:
        raise ValueError('Incompatible fields')from None
    y=sum((x^(6*b[i]))<<(4*i)for i,x in enumerate(c))
    w=advance(y,4) if mode=='early' else y
    if six(w,mode)!=(tuple(record),k):
        raise ValueError('Incompatible selector or fields')
    return w

def test():
    out={}
    for mode in ('early','late'):
        seen=Counter()
        fixtures={}
        for w in range(D.N):
            r,k=six(w,mode)
            assert inverse(r,k,mode)==w
            assert advance(w,6)==w and advance(w,4)&15==D.nibble(w,2)
            seen[r]+=1
            if w in (0x033F,0x3F0C,0x03A3,0x03C3,0x05A5,0x05C5,0x3003):
                fixtures[f'{w:04X}']=dict(s00=[f'{i:04X}'for i in r[:2]],m09_low=list(r[2:]),selector=f'{k:02b}')
        assert max(seen.values())==4
        for bad in (-1,4,5):D.reject(inverse,r,bad,mode)
        D.reject(inverse,(D.N,*r[1:]),0,mode)
        out[mode]=dict(words=D.N,classes=len(seen),peak=max(seen.values()),fixtures=fixtures)
    return out

if __name__=='__main__':print(json.dumps(test(),indent=2,sort_keys=True))
