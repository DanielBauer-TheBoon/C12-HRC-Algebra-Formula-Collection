"""Check the slot minimum by enumeration with a coordinate-based update.

Run python3 -B scan.py from the examples directory.
Use --lean to compare the compiled Lean functions after building ../proofs.
"""
import argparse
from Anwendung import hrcq16
from array import array
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
from subprocess import check_output
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

SOURCE = """import Observation
def main : IO Unit := do
  for x in [:65536] do
    IO.println s!"{Observation.s00 x} {Observation.m09 x} {Observation.step x}"
"""
N = 65536
DIGEST = 'a2f4476e944c68dac3311e3b126de6d1a200e39382322b23c999149c80c76979'

def check(source, lean=False, project=None):
    if not __debug__:
        raise RuntimeError('Assertions required')
    source = Path(source)
    if source.suffix.lower() == '.zip':
        with ZipFile(source) as archive:
            b = archive.read('HRCQ_Formsprache_017/Anwendung/Klassen.bin')
    else:
        b = source.read_bytes()
    assert len(b) == 72 * N * 2 and sha256(b).hexdigest() == DIGEST
    def column(i):
        a = array('H')
        a.frombytes(b[2*N*i:2*N*(i+1)])
        if sys.byteorder != 'little':
            a.byteswap()
        return a
    # S00 is the first column. M09 follows 24 S columns and eight M columns.
    s,m = column(0),column(32)
    # Calculate M48 from explicit coordinates with no bit-shift formula.
    coords = list(product(range(4),range(2),range(2)))
    mask = [sum(1 << (15-i) for i,q in enumerate(coords)
                if sum(abs(z-y) for z,y in zip(p,q))==1) for p in coords]
    def step(x):
        return sum(((x & a).bit_count() & 1) << (15-i) for i,a in enumerate(mask))
    nxt = list(map(step,range(N)))
    assert all(hrcq16._advance(i)==nxt[i] for i in range(N))
    print("M48 against coordinate neighbours on every start passed.")
    if lean:
        with TemporaryDirectory() as tmp:
            f=Path(tmp)/'Scan.lean'
            f.write_text(SOURCE,encoding='utf-8')
            out=check_output(['lake','env','lean','--run',str(f)],text=True,cwd=project)
        actual=[tuple(map(int,r.split())) for r in out.splitlines()]
        assert len(actual)==N
        for i,rec in enumerate(actual):
            assert rec==(s[i],m[i],nxt[i]),i
        print('Lean vs S00, M09 and coordinate-based M48 on 65,536 starts passed.')
    # A bit in a twelve-bit mask records disagreement at the relevant slot.
    rows = (0x033F,0x3333,0x3F03)*2 + (0x0001,0x0001,0x0104)*2
    hist=[0]*4096
    witnesses={}
    for word in range(N):
        x=word
        diff=0
        for i in range(6):
            if s[x]!=rows[i]:
                diff|=1<<i
            if m[x]!=rows[i+6]:
                diff|=1<<(i+6)
            x=nxt[x]
        hist[diff]+=1
        witnesses.setdefault(diff,word)
    assert hist[0]==1 and witnesses[0]==0x033F
    def count(js):
        keep=sum(1<<j for j in js)
        return sum(c for d,c in enumerate(hist) if d&keep==0)
    assert [count((*range(k),*range(6,6+k))) for k in range(1,7)]==[16,8,2,2,2,1]
    assert count(range(6))==16 and count(range(6,12))==64
    for n in range(4):
        passed=[js for js in combinations(range(12),n) if count(js)==1]
        assert passed==([] if n<3 else [(j,8,11) for j in range(6)])
    print('All choices of up to three slots checked. Six minimal triples.')
    print('Any S00 slot together with M09 at phases 2 and 5')
    return passed

if __name__=='__main__':
    base=Path(__file__).resolve().parent
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path,nargs="?",default=base/"Anwendung/Klassen.bin")
    parser.add_argument("--lean",action="store_true",help="compare the compiled Lean functions")
    parser.add_argument("--project",type=Path,default=base.parent/"proofs",help="built Lake project")
    args=parser.parse_args()
    check(args.source,args.lean,args.project)
