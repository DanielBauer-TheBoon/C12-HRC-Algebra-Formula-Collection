"""Die selben Ausdrücke liefern die editierbare Tabelle und die Lean-Satzinstanzen.
Zusätzliche Buchaussagen zu Mengen, Modulo und Geometrie prüft Vergleich.lean.
Die Zeichen =, <1, <2 sind die zuvor typisierten Eingangsplätze."""
import re
from fractions import Fraction as Q
from pathlib import Path
from functools import reduce
from itertools import product
import operator as op

D=Path(__file__).resolve().parent
funk={'+':op.add,'−':op.sub,'×':op.mul,'÷':op.truediv}
namen={'+':'plus','−':'minus','×':'mal','÷':'geteilt'}
class Wort(str):
    def __add__(a,b):return Wort(f'{a} {b} & + >')
    def __sub__(a,b):return Wort(f'{a} {b} & − >')
    def __mul__(a,b):return Wort(f'{a} {b} & × >')
    def __truediv__(a,b):return Wort(f'{a} {b} & ÷ >')
def w(z):return Wort(str(z))
def summe(x):return reduce(op.add,map(w,x))
def numcode(n):
    assert n>=0
    return '0' if n==0 else '1'+str((n-1)%2)+numcode((n-1)//2)
def whole(z):
    return f'(ganz ({z}))'
def lese(wort,values):
    stack=[];tokens=iter(wort.split());codes=[]
    for t in tokens:
        if t=='&':
            f=next(tokens)
            if f not in namen or next(tokens)!='>' or len(stack)<2:raise ValueError(wort)
            b,v=stack.pop();a,u=stack.pop()
            stack.append((funk[f](a,b),f'(.bin .{namen[f]} {u} {v})'))
            codes.append({'+' : '100','−':'101','×':'110','÷':'111'}[f])
        elif t in ('=','<1','<2'):
            if len(values)!=(1 if t=='=' else 2):raise ValueError('Eingabetyp')
            j=int(t=='<2');stack.append((values[j],f'(.var {j})'));codes.append('01'+numcode(j))
        elif re.fullmatch(r'-?(0|[1-9][0-9]*)',t):
            z=int(t);stack.append((Q(z),f'(.konst {whole(z)})'))
            codes.append(('001'+numcode(-z-1) if z<0 else '000'+numcode(z))+'0')
        else: raise ValueError(t)
    if len(stack)!=1:raise ValueError('Term')
    return (*stack[0], '1'+numcode(len(codes))+''.join(codes))
def ln(a):
    return f'⟨({a.numerator}),{a.denominator},by decide⟩'
def baue():
    cases=[]
    def add(idx,wort,soll,*werte):
        args=[Q(r) for r in werte]
        value,term,bits=lese(wort,args)
        assert value==Q(soll),(idx,value,soll)
        cases.append((idx,str(wort),args,Q(soll),term,bits))
    x=w('=');l=w('<1');r=w('<2')
    add('B01.a',(w(6)/8)-(w(3)/4),0)
    add('B01.b',(w(6)/8)/(w(2)/3),'9/8')
    add('B02.a',x+3-12,2,11)
    add('B02.b',(x+3-12)/12,'1/6',11)
    add('B03.a',summe([18,16,18,0])*4/72,'26/9')
    add('B04.a',w(4)*x/2,6,3)
    add('B04.b',w(-4)*x/2,-6,3)
    add('B04.c',(l+r)*12,0,6,-6)
    add('K01.a',l+r,'3/10','1/10','1/5')
    add('K01.b',l-r,'-1/22517998136852480','3/10','1351079888211149/4503599627370496')
    add('K02.a',l*l+r*r,5,1,2)
    det=lambda a,b,c,d:w(a)*d-w(b)*c
    d=det(2,1,1,-1)
    add('K03.a',det(5,1,1,-1)/d,2)
    add('K03.b',det(2,5,1,1)/d,1)
    add('K03.c',w(2)*l+r-5,0,2,1)
    add('K03.d',l-r-1,0,2,1)
    add('K04.a',x*x-2,'1/4','3/2')
    add('K04.b',(w(1)*x+0)*x-2,'1/4','3/2')
    add('K04.c',x*x-2,-1,1)
    add('K04.d',x*x-2,2,2)
    pts=[(6,0),(5,3),(3,5),(0,6)]
    add('K05.a',summe(det(*p,*q) for p,q in zip(pts,pts[1:]))*4/72,'26/9')
    add('K05.b',x-3,'-1/9','26/9')
    add('K06.a',summe([1]*8)/6,'4/3')
    add('K07.a',(l+r)*6/12,0,1,-1)
    add('K07.b',w(2)*l-r-r,4,1,-1)
    add('K07.c',w(2)*l-r-r,-4,-1,1)
    add('K07.d',(l-r)*6/12,4,4,-4)
    s=summe(w(i)*i for i in range(4))/64
    add('K08.a',s,'7/32')
    add('K08.b',s+w(1)/8,'11/32')
    add('K08.c',x-w(1)/3,'-11/96','7/32')
    add('K08.d',x-w(1)/3,'1/96','11/32')
    add('K09.a',w(1)/(w(1)-x),'2/3','-1/2')
    add('K09.b',w(1)+x+x*x,'3/4','-1/2')
    add('K09.c',x*x*x/(w(1)-x),'-1/12','-1/2')
    add('K10.a',w(3)*x-w(2)*7,4,6)
    add('K10.b',w(5)*x-w(2)*7,6,4)
    add('K11.a',summe([3,3,3,3])/2,6)
    for k,j in enumerate('abc'):add('K12.'+j,w(4)*x-2,[-2,2,6][k],k)
    return cases
def dateien():
    cases=baue()
    lines=['ID\tEingabe\tFormsprache\tSoll\tBits']
    lean=['import Schrift','import Binaer','open Grundalgebra','namespace Sprachtabelle',
          'set_option maxRecDepth 8192','set_option maxHeartbeats 1600000',
          'def umgebung (x y : Q) : Belegung := fun i => if i == 0 then x else y',
          'def trifft (o : Option Q) (q : Q) : Bool := match o with | none => false | some v => gleich v q',
          'structure Probe where','  id : String','  args : String','  ausdruck : Term','  ziel : Q','  env : Belegung']
    ids=[]
    for k,wort,args,soll,term,bits in cases:
        values=','.join(map(str,args)) or '_'
        lines.append('\t'.join([k,values,wort,str(soll),bits]))
        ident='p'+k.replace('.','_');ids.append(ident)
        a,b=(args+[Q(0),Q(0)])[:2]
        lean+=['',f'def {ident} : Probe := ⟨"{k}", "{values}", {term}, {ln(soll)}, umgebung {ln(a)} {ln(b)}⟩',
               f'theorem {ident}_wert : trifft (direkt {ident}.env {ident}.ausdruck) {ident}.ziel = true := by decide']
    lean.extend(['','def alle : List Probe := ['+', '.join(ids)+']','']+[f'#print axioms {i}_wert' for i in ids]+['end Sprachtabelle'])
    return {'Sprachtabelle.tsv':'\n'.join(lines)+'\n','Sprachtabelle.lean':'\n'.join(lean)+'\n'}
if __name__=='__main__':
    import sys
    if not __debug__:raise SystemExit('Python ohne -O starten')
    for f,txt in dateien().items():
        if sys.argv[1:]==['--schreiben']:(D/f).write_text(txt,encoding='utf-8')
        else:assert (D/f).read_text(encoding='utf-8')==txt,f
    print(len(baue()),'Rechenwege ·',len(set(r[0][:3] for r in baue())),'Buchkennungen')

