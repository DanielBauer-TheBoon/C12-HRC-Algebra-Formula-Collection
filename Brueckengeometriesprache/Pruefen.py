"""Ein Prüfaufruf. Lean 4.11.0 / Lake 5, Python 3.10+ und Node.js 18+."""
from pathlib import Path
import csv, subprocess, re, sys, os, shutil, tempfile, hashlib
from collections import Counter

D=Path(__file__).resolve().parent
os.chdir(D)
os.environ['PYTHONUTF8']='1'
os.environ['PYTHONDONTWRITEBYTECODE']='1'
sys.dont_write_bytecode=True
if not __debug__: raise RuntimeError('Python ohne -O starten')

def lauf(cmd,ok=True):
    p=subprocess.run(cmd,capture_output=True,encoding="utf-8")
    s=p.stdout+p.stderr
    if ok!=(p.returncode==0):
        print(s);raise RuntimeError(str(cmd))
    return s.strip()

def lean():
    t=lauf(['lean','--version'])
    if 'version 4.11.0,' not in t: raise ValueError(t)
    print(t)
    s=lauf(['lake','exe','vergleich'])
    if 'warning:' in s or 'sorryAx' in s or 'Classical.choice' in s:raise RuntimeError(s)
    f=re.findall(r"^.*?'([^'\n]+)' (does not depend on any axioms|depends on axioms: \[.*?\])\s*$",s,re.M)
    proof=dict(f)
    assert len(proof)==99,(len(proof),s[-3000:])
    pattern=['does not depend on any axioms','depends on axioms: [propext]','depends on axioms: [propext, Quot.sound]']
    a=Counter(proof.values())
    assert [a[p] for p in pattern]==[19,7,73]
    assert all(proof['Vergleich.'+k]==pattern[0] for k in [x.split('\t')[0] for x in Path('DE.tsv').read_text(encoding='utf-8').splitlines()])
    assert 'Gesamtvergleich | 39 unabhängige Referenzwerte | OK' in s
    print('Gesamtvergleich | 39 unabhängige Referenzwerte | OK')
    probe = 'K04.a | Falsche Rechnung mit passendem falschem Sollwert erkannt | OK'
    assert probe in s
    print(probe)
    assert 'Zeichentafel | 5 Struktur- und 4 Rechenzeichen | OK' in s
    print('Zeichentafel | 5 Struktur- und 4 Rechenzeichen | OK')
    assert 'PASS | 39 Rechenwege | 16 Referenzfälle | Schutzprobe' in s
    lines=[x for x in s.splitlines() if x.endswith('Bit | OK')]
    assert len(lines)==39
    for line in lines:print(line)
    out='\n'.join(k+'\t'+proof[k] for k in sorted(proof))+'\n'
    if '--export' in sys.argv:Path('Satzregister.tsv').write_text('Lean\tAxioms\n'+out,encoding='utf-8')
    else: assert Path('Satzregister.tsv').read_text(encoding='utf-8')=='Lean\tAxioms\n'+out
    print('Lean | 99 Prüfbelege | 19 ohne Axiome | 7 nur propext | 73 propext und Quot.sound')
    print('Referenzteil | 16 von 16 ohne Axiome')
    daten=Path('Sprachtabelle.tsv').read_text(encoding='utf-8').splitlines()
    j=next(i for i,row in enumerate(daten) if row.startswith('K04.a\t'))
    original=daten[j].split('\t')
    assert original[3]=='1/4'
    exe=D/'.lake'/'build'/'bin'/('vergleich.exe' if os.name=='nt' else 'vergleich')
    with tempfile.TemporaryDirectory() as h:
        for i,bad,reason in [(3,'1/3','Sollwert'),(2,original[2].replace('−','+'),'Term oder Rückschrift'),
                             (4,original[4][:-1],'Bitvergleich'),(1,'3/0','Eingabe'),
                             (2,'= & × >','Syntax'),(3,'1/0','Zahl oder Nenner')]:
            fields=original.copy();fields[i]=bad
            z=daten.copy();z[j]='\t'.join(fields)
            f=Path(h)/'Test.tsv';f.write_text('\n'.join(z)+'\n',encoding='utf-8')
            m=lauf([str(exe),str(f)],ok=False)
            assert m.endswith('FEHLER | K04.a | '+reason),m
            print('Erwartete Sperre K04.a |',reason)

def zellen():
    import Zelltest
    Zelltest.main()
    with tempfile.TemporaryDirectory() as h:
        p=Path(h)
        for f in ('kontakt.py','raumsyntax.py','Simplex.py'):shutil.copyfile(f,p/f)
        Zelltest.schreibe_katalog(p)
        print(lauf([sys.executable,str(p/'kontakt.py')]))
        lauf([sys.executable,str(p/'Simplex.py')])
        with (p/'Bilanz.csv').open(encoding='utf-8-sig') as file:
            M=[(int(r['Zustaende']), int(r['Klassen'])) for r in csv.DictReader(file,delimiter=';')]
        assert M==[(5,4),(19,9),(167,29)]
        print('Simplex | Strecke 5/4 | Dreieck 19/9 | Tetraeder 167/29')

def sha():
    if not Path('SHA256SUMS.txt').exists():return
    rows=Path('SHA256SUMS.txt').read_text(encoding='utf-8').splitlines()
    for r in rows:
        digest,f=r.split('  ',1)
        if hashlib.sha256(Path(f).read_bytes()).hexdigest()!=digest:raise ValueError(f)
    print('SHA-256 |',len(rows),'Dateien stimmen überein')

if __name__=='__main__':
    sha()
    lean()
    print(lauf([sys.executable,'Tabellenquelle.py']))
    zellen()
    if '--nur-kern' not in sys.argv:
        print(lauf([sys.executable,'Lesen.py','--check']))
        print(lauf(['node','Lesetest.cjs',*['Lesen/'+tag+'.html' for tag in ('DE','EN','RU','ZH')]]))
    sha()
    print('PASS_SCOPED')

