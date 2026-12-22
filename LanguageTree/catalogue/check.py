"""Cross-check the HTML, both CSVs and the adjacent Lean source register."""
from pathlib import Path
import csv, json, re, sys
P = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit('Run without -O.')

def rows(p):
    with p.open(encoding='utf8', newline='') as f:
        return list(csv.DictReader(f))

html = (P/'index.html').read_text(encoding='utf8')
records, pairs, samples = json.loads(html.split('id="records">')[1].split('</script>')[0])
assert records == rows(P/'addresses.csv')
assert pairs == rows(P/'pairs.csv')
book = {r['address']:r for r in records}
assert len(book) == len(records) == 412
by_scope = lambda ns: {k for k in book if k.startswith(ns+'/')}
assert [len(by_scope(k)) for k in ['TREE1','LK1','CASE1','FIELD8']] == [123,200,26,63]
assert {'LK1/'+k for k in samples} == by_scope('LK1')
assert all(len(ex)==5 and all(ex) for ex in samples.values())
assert sum(r['same_id']!='' for r in records)==104
for k,r in book.items():
    ns, name = k.split('/')
    assert {q for q in book if q!=k and q.split('/')[1]==name} == set(r['same_id'].split())
    for target in r['links'].split():
        assert k in book[target]['links'].split()
    if ns=='TREE1':
        seen=set()
        while k!='TREE1/HRCQ':
            assert k not in seen and k.startswith('TREE1/')
            seen.add(k)
            k=book[k]['parent']
    if ns=='LK1':
        assert all(r[lang] for lang in ['en','de','ru','zh'])
        for column,group in [('tafel','Tafel'),('replay','Replay'),('comparison','Statement')]:
            assert r[column]==group+'.'+name.replace('.','_')
    if ns=='CASE1':
        n,m,t,u=[int(r[c]) for c in ('words','constructions','routes','triples')]
        assert (n==m==t==u==0 and r['first_conflict']!='none') or (
            min(n,m,t)>0 and max(n,m,t)<=u<=n*m*t and r['first_conflict']=='none')
fields=[book[k] for k in by_scope('FIELD8')]
assert sum(not x['links'] for x in fields)==35
assert sum(q.startswith('LK1/') for r in fields for q in r['links'].split())==272
readers,methods=({a for a,r in book.items() if r['kind']==v} for v in ['reader','method'])
assert len(pairs)==1152 and {(r['reader'],r['method'])for r in pairs}=={(a,b)for a in readers for b in methods}
for row in pairs:
    for label in ('aligned','station','unknown'):
        c,u,p,b=[int(row[label+'_'+x]) for x in ['classes','unique','peak','bits']]
        assert 0<=u<=c<=65536 and 2*(c-u)<=65536-u<=(c-u)*p and b==(p-1).bit_length()
print('PASS 412 addresses, 52 shared names, 200 formula records and 1152 pair rows')
proofs=Path(sys.argv[1]) if len(sys.argv)>1 else P.parent/'proofs'
sources=rows(proofs/'Register.csv')
claims={k for r in records for field in ('werk','tafel','replay','comparison') for k in r[field].split()}
assert claims=={a['declaration'] for a in sources if a['group'] in ('Werk','Tafel','Replay','Statement')}
assert len(claims)==686
text=(proofs/'Replay.lean').read_text(encoding='utf8')
lines=dict(re.findall(r'^theorem (\w+) : (.+?) := by decide', text,re.M))
assert lines=={r['replay'].split('.')[1]:r['proposition'] for r in records if r['replay']}
print('PASS 686 theorem names and 200 exact Replay propositions')
