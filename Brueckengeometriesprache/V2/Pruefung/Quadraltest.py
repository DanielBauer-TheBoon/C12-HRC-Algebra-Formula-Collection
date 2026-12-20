"""Systematische direkte Rücklese und vollständige Nachbarprobe auf zwei Ebenen."""
from Wuerfel import katalog
from Formprobe import *
from random import Random
q=[[18,16,18,0] for _ in range(4)]
b=[[17,17,18,0],q[1],q[2],[19,15,18,0]]
def vier(m):return packe(m)[0]
assert vier(q)==vier(b)==(208,-64,0,-32)
for m in (q,b):
    assert lies(*packe(m))==m
for i,j in INDICES:
    e=[[int((u,v)==(i,j)) for v in range(4)] for u in range(4)]
    assert lies(*packe(e))==e
    assert vier(punktprodukt(q,e))[0]==q[i][j]
    assert vier(punktprodukt(b,e))[0]==b[i][j]
e=[[1,0,0,0]]+[[0,0,0,0] for _ in range(3)]
assert vier(punktprodukt(q,e))==(18,-18,18,18)
assert vier(punktprodukt(b,e))==(17,-17,17,17)
assert vier(punktprodukt(q,q))==(3616,-1024,0,-512)
assert vier(punktprodukt(b,b))==(3620,-1028,-8,-510)
assert lesewerte({p:feld(q)[p] for p in FREI})==(70,-34,34,36)
r=Random(20261220)
for _ in range(1000):
    m=[[Q(r.randint(-50,50),r.randint(1,12)) for i in range(4)] for j in range(4)]
    assert lies(*packe(m))==m
print('Quadraltrix16 | 16 Einheitsmatrizen, 2 Gegenproben, 1000 rationale Tafeln | 16/16 Rückweg je Fall')
k=katalog(2)
M=[{tuple('0*1'.index(c) for c in w) for i,w in enumerate(k.worte) if bits>>i&1} for bits in k.teile]
def xwerte(a):return {x for x,y in a}
beide=rechts=0
for a,b in product(M,repeat=2):
    C,L,R=verbund(a,b)
    assert trenne(C,L,R)==(a,b)
    assert (not R)==(xwerte(b)<=xwerte(a))
    assert (not L)==(xwerte(a)<=xwerte(b))
    assert (not (R or L))==(xwerte(a)==xwerte(b))
    assert all((u,v,w) in C for x,y,z in C for u,v,w in product(*[(0,1,2) if i==1 else (i,) for i in (x,y,z)]))
    beide+=int(not(L or R))
    rechts+=int(not R)
print('XY × XZ |',len(M)**2,'Paare | beide direkt',beide,'| B direkt',rechts,'| alle mit Rest exakt')
print('PASS_SCOPED')
