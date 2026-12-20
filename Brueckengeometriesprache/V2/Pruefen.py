"""Einzelaufruf in einem temporären Bauordner. Python ab 3.10, Lean 4.11, Lake 5, Node 18+."""
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
from hashlib import sha256
import shutil, os, re, subprocess, sys
ROOT=Path(__file__).resolve().parent
D=ROOT/"Pruefung"
os.chdir(ROOT)
os.environ.update(PYTHONDONTWRITEBYTECODE="1",PYTHONUTF8="1",LEAN_NUM_THREADS="3")
if not __debug__: raise RuntimeError("Python ohne -O starten")
if (ROOT/'SHA256SUMS.txt').exists():
    for line in (ROOT/'SHA256SUMS.txt').read_text(encoding="utf-8").splitlines():
        h,f=line.split("  ",1)
        assert sha256(Path(f).read_bytes()).hexdigest()==h,f
def run(args,cwd=D):
    r=subprocess.run(args,cwd=cwd,encoding='utf-8',stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(r.stdout.rstrip(),flush=True)
    r.check_returncode()
    return r.stdout
run([sys.executable,'pruefe_sprache.py'],ROOT)
run([sys.executable,'pruefe_wuerfel.py'],ROOT)
from Verlauf import lauftext
for n in range(257):assert 'Differenz 0.' in lauftext(n)
for n in (15,16):assert lauftext(n) in (ROOT/'Endlauf.txt').read_text(encoding='utf-8')
print('Endlauf | 0 bis 256 | Rückkehr zur Ausgangszahl und beide Textprotokolle korrekt',flush=True)
os.chdir(D)
with TemporaryDirectory() as work:
    tmp=Path(work)
    assert sha256(Path('Grundalgebra.zip').read_bytes()).hexdigest()=='e9d513dc521e270f3016f69fecc2527e5c7929f6865a468af96d7d26d1e2a766'
    with ZipFile('Grundalgebra.zip') as z:z.extractall(tmp)
    alpha=tmp/'HRC-Q_Brueckengeometriesprache_Alpha_0.1.0'
    run([sys.executable,'Pruefen.py'],alpha)
    os.environ['LEAN_PATH']=os.pathsep.join(map(str,[alpha/'.lake/build/lib',tmp]))
    for geo in 'BaseBridge DenominatorChar QFracBridge CubeScaleRecovery CommonDenom Quadraltrix16Map CubicDecomposition'.split():
        name='GEO_'+geo
        shutil.copyfile(D/(name+'.lean'),tmp/(name+'.lean'))
        run(['lean','-o',name+'.olean',name+'.lean'],tmp)
    decls=[]
    for mod in 'Aufbau Direkt Dynamik Ring Bezug Umlauf Anteil Zwischenform Kombination Belegung Bindung VierFelder Quadral Verbund Adresse Wuerfelzahl'.split():
        name=mod+'.lean'
        shutil.copyfile(D/name,tmp/name)
        result=run(['lean','-o',mod+'.olean',name],tmp)
        assert not any(w in result for w in ['warning:', 'sorryAx', 'Classical.choice','error:'])
        decls+=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[.*?\])\s*$",result,re.M)
    assert len(set(decls))==len(decls)==109,(len(decls),len(set(decls)))
    print('V2 |',len(decls),'Lean-Prüfbelege | 0 sorryAx | 0 Classical.choice')
    for f in ('Beispiele','Wuerfel','Markierung','Schreibprobe','Anschluss','Umlauf','Kontakt','Harmonik','Quadraltest'):
        args=[str(alpha)] if f not in ('Umlauf','Kontakt','Harmonik') else []
        print('\n###',f,flush=True)
        run([sys.executable,f+'.py',*args])
    print("PASS_SCOPED | PHYSICAL_VALIDITY_NOT_TESTED")

