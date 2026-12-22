"""Generate a continuous HTML reading edition from the page-matched text.
Run this script after Typeset.py. Requires only the Python standard library.
"""
from pathlib import Path
import re,html,csv
p=Path(__file__).resolve().parent
def read(name):return (p/name).read_text(encoding='utf8')
pages=re.split(r'^PAGE [0-9]+   ',read('The_Language_Tree.txt'),flags=re.M)[1:]
assert len(pages)==44
sections=[v.rstrip().split('\n',2) for v in pages]
def e(s):return html.escape(s,quote=False)
def link(h,t):return f'<a href="{h}">{e(t)}</a>'
with (p.parent/'proofs/Register.csv').open(encoding='utf8') as f: reg={r['declaration']:r['file'] for r in csv.DictReader(f)}
def rich(s):
 def match(m):
  t=m[0]
  if t in reg:return link('../proofs/'+reg[t],t)
  if t.lower().startswith('page '):return link('#p'+t.split(' ')[1],t)
  if t.startswith(('TREE1/','CASE1/','LK1/','FIELD8/')):return link('../catalogue/index.html#'+t,t)
  if t.endswith('.lean') and (p.parent/'proofs'/t).is_file():return link('../proofs/'+t,t)
  return e(t)
 return re.sub(r'\b(?:[Pp]age [0-9]{1,2}|[A-Za-z]+\.[A-Za-z0-9_]+|(?:TREE1|LK1|CASE1|FIELD8)/[A-Za-z0-9]+(?:\.[0-9]+)?)\b',match,e(s))
style="""*{box-sizing:border-box}html{font:118%/1.53 Georgia,serif;color:#172734;background:#fffef9}body{max-width:48rem;padding:1.6rem 1.15rem;margin:auto}
a{color:#174c62;text-underline-offset:.2em}a:focus-visible,div:focus-visible{outline:3px solid #923e23}
nav,small,summary,.top{font:normal .83rem/1.5 system-ui,sans-serif}
nav{display:flex;flex-wrap:wrap;gap:.45rem 1.4rem;padding:.7rem 0;border-block:1px solid #aeb8b7}
section{margin:2.4rem 0;padding-top:1.15rem;border-top:1px solid #849394;scroll-margin:.75rem}
h1,h2,h3{font-weight:400;line-height:1.15;color:#18374a;margin:.6rem 0 1.1rem}h1{font-size:clamp(2rem,7vw,3rem)}h2{font-size:1.82rem}h3{font-size:1.24rem;font-weight:bold;margin:1.65rem 0 .45rem}
small{font-weight:600;letter-spacing:.08em;color:#8f442b}p{margin:.5rem 0 1rem;overflow-wrap:anywhere}pre,.formula{font:normal .9rem/1.5 Consolas,monospace;white-space:pre-wrap;overflow-wrap:anywhere;padding:.6rem 0;color:#163f58}pre{padding-left:1rem;border-left:2px solid #8f442b}
.wrap{overflow-x:auto;margin:1rem 0}table{width:100%;border-collapse:collapse;font-size:.94rem;font-variant-numeric:tabular-nums}th,td{font-weight:normal;text-align:left;padding:.32rem .55rem;border-bottom:1px solid #d5d7d4;white-space:pre-line}thead th{border-block:1px solid #677b87;font:bold .82rem/1.5 system-ui,sans-serif;color:#18374a}
.linkline{display:flex;justify-content:space-between;margin:1rem 0}.branch{font-weight:bold;margin:1.45rem 0 .2rem}ul{margin:0;padding:0;list-style:none}li{margin:.2rem 0}
@media print{html{font-size:11pt}nav,.linkline{display:none}section{break-before:page;border:0}a{color:inherit;text-decoration:none}.wrap{overflow:visible}table{font-size:10pt}tr{break-inside:avoid}}"""
out=['<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>The Language Tree · Reading edition</title><style>'+style+'</style><body><nav aria-label="Companion"><a href="../index.html">Companion</a><a href="#p2">Contents</a><a href="The_Language_Tree.pdf">PDF</a><a href="The_Language_Tree.txt">Text</a><a href="../lab/index.html">Exercises</a><a href="../catalogue/index.html">Catalogue</a></nav><main>']
a=out.append
headings=set(re.findall(r"^sect\('([^'\n]+)'\)",read('Typeset.py'),re.M))
headings.update(['English   ·   recovered record','German   ·   change of template','English   ·   back-translation'])
for no,(k,title,body) in enumerate(sections,1):
 h='h1' if no==1 else 'h2'
 a(f'<section id="p{no}" aria-labelledby="heading{no}"><small>PAGE {no} &nbsp; / &nbsp; {e(k)}</small><{h} id="heading{no}">{e(title)}</{h}>')
 lines=body.strip().splitlines()
 i=0
 while i<len(lines):
  s=lines[i];i+=1
  if not s:continue
  if no==2 and re.match(r'^([IV]+)  ',s):
   a('<p class="branch">'+e(s)+'</p>');continue
  if no==2 and i<len(lines) and lines[i].startswith('Page '):
   n=lines[i].split()[1];i+=1
   a('<div>'+link('#p'+n,s+' · '+n)+'</div>');continue
  if s in headings:
   a('<h3>'+e(s)+'</h3>');continue
  if no!=1 and '   /   ' in s:
   rows=[s.split('   /   ')]
   while i<len(lines) and '   /   ' in lines[i]:
    rows.append(lines[i].split('   /   '));i+=1
   assert len(set(map(len,rows)))==1,(no,rows[:2])
   a('<div class="wrap" role="region" aria-label="Table on page '+str(no)+'" tabindex="0"><table><thead><tr>'+''.join('<th scope="col">'+e(t)+'</th>' for t in rows[0])+'</tr></thead><tbody>')
   for row in rows[1:]:
    a('<tr><th scope="row">'+rich(row[0])+'</th>'+''.join('<td>'+rich(t)+'</td>' for t in row[1:])+'</tr>')
   a('</tbody></table></div>');continue
  if s.startswith('theorem ') or s.startswith('python3 '):
   block=[s]
   while i<len(lines) and lines[i].startswith(('    ','  ','python3 ')):
    block.append(lines[i]);i+=1
   a('<pre><code>'+e('\n'.join(block))+'</code></pre>');continue
  cl=' class="formula"' if s.startswith(('{','HRCQ-015.1')) or ('  'in s and len(s)<80) else ''
  a('<p'+cl+'>'+rich(s)+'</p>')
 a('<nav class="linkline" aria-label="Page '+str(no)+' navigation">'+(link('#p'+str(no-1),'Previous') if no>1 else '')+link('#p2','Contents')+(link('#p'+str(no+1),'Next') if no<44 else '')+'</nav></section>')
a('</main></body></html>')
(p/'reading.html').write_bytes(('\n'.join(out)+'\n').encode())
print('Reading edition complete.')
