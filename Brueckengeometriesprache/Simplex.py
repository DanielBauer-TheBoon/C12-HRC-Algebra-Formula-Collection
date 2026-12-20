"""Alle Teilkomplexe eines einzelnen Simplex. Zellmaske = Bitset der nichtleeren Teilmengen."""
from itertools import permutations
from pathlib import Path
from collections import Counter
import csv,json
P=Path(__file__).parent
out={};summ=[];data=[]
for d in range(1,4):
 n=d+1
 cells=sorted(range(1,2**n),key=lambda c:(c.bit_count(),c))
 names=[''.join('ABCD'[j] for j in range(n) if c>>j&1) for c in cells]
 parts=[sum(1<<j for j,y in enumerate(cells) if y&x==y and y!=x) for x in cells]
 masks=[0]
 for i,b in enumerate(parts):masks += [m|1<<i for m in masks if m&b==b]
 S=set(masks)
 perm=[[cells.index(sum(1<<p[j] for j in range(n) if x>>j&1)) for x in cells] for p in permutations(range(n))]
 def tr(m,p):return sum(1<<k for j,k in enumerate(p) if m>>j&1)
 def run(m,rev=False):
  for j in (reversed(range(len(cells))) if rev else range(len(cells))):
   if m^(1<<j) in S:m^=1<<j
  return m
 rows=[];periods=Counter();reps=[];ways={0:1}
 for m in sorted(masks):
  r=min(tr(m,p) for p in perm);reps.append(r)
  a=sum(1<<j for j in range(len(cells)) if (m^(1<<j)) in S)
  plus=a&~m;minus=a&m
  if m:ways[m]=sum(ways[m^(1<<j)] for j in range(len(cells)) if minus>>j&1)
  derived=minus
  for j,b in enumerate(parts):
   if minus>>j&1:derived|=b
  assert derived==m and run(run(m),True)==m
  k=1;t=run(m)
  while t!=m:
   k+=1;t=run(t);assert k<=len(S)
  periods[k]+=1
  rows.append([m,r,plus,minus,run(m),run(m,True),k])
  data.append([d,*rows[-1],ways[m]])
 assert len(S)==len(set(x[2] for x in rows))==len(set(x[3] for x in rows))
 ch=sum(r[2].bit_count()+r[3].bit_count() for r in rows)
 summ.append([d,len(cells),len(S),len(set(reps)),ch,len(cells)*len(S)-ch,ways[max(S)],str(dict(sorted(periods.items())))])
 out[d]={'names':names,'rows':rows,'classes':len(set(reps))}
 print(summ[-1])
(P/'simplex.json').write_text(json.dumps(out,separators=(',',':')))
for name,rows in [('Zustaende',[['d','Maske','Vertreter','Plus','Minus','Pass_vor','Pass_zurueck','Periode','Streng_wachsende_Aufbaufolgen_ab_leer']]+data),('Bilanz',[['d','Zellen','Zustaende','Klassen','Wechsel','Fix','Aufbaufolgen_bis_voll','Passperiode_zu_Anzahl_Zustaende']]+summ)]:
 with (P/(name+'.csv')).open('w',encoding='utf-8-sig',newline='') as h:csv.writer(h,delimiter=';').writerows(rows)
