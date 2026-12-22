"""Check the Language Tree companion in place, using local programs only.
Default: hashes, index, proof register links, example, D4 and optional Node checks.
--full: add all program sweeps, a Lean build and implementation comparisons.
"""
from pathlib import Path
import argparse, csv, hashlib, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

ROOT = Path(__file__).resolve().parent

def require(test, message):
    if not test:
        raise SystemExit(message)

def manifest():
    entries = (ROOT / 'SHA256SUMS.txt').read_text(encoding='ascii').splitlines()
    seen = set()
    for line in entries:
        digest, name = line.split('  ', 1)
        p = (ROOT / name).resolve()
        require(ROOT in p.parents and p.is_file() and p not in seen, 'Invalid path '+name)
        require(hashlib.sha256(p.read_bytes()).hexdigest() == digest, 'Changed file '+name)
        seen.add(p)
    for sub in ('lab','proofs','book','survey','catalogue','examples'):
        require(any((ROOT/sub) in p.parents for p in seen), 'Missing group '+sub)
    print(f'PASS {len(seen)} listed files match SHA256SUMS.txt',flush=True)

def book():
    text=(ROOT/'book/The_Language_Tree.txt').read_text(encoding='utf8')
    pages=re.findall(r'^PAGE (\d+)  ',text,re.M)
    require(pages==list(map(str,range(1,45))), 'Reading edition page numbers')
    with (ROOT/'proofs/Register.csv').open(encoding='utf-8',newline='') as f:
        names={r['declaration'] for r in csv.DictReader(f)}
    require(len(names)==1300,'Register length')
    require({'Joint.both','JointReturn.exactlySeven','RoundTrip.complete','Statement.M02'}<=names,'Missing name')
    require((ROOT/'book/The_Language_Tree.pdf').read_bytes().startswith(b'%PDF-'),'PDF')
    require(all(x in text for x in ('15,120','3,600','53C5','035F','1,300','1,152','412')), 'Missing example')
    print('PASS 44 text pages, companion PDF and 1,300 registered names',flush=True)

def run(*cmd):
    print('Running',*cmd[1:],flush=True)
    subprocess.run(cmd,cwd=ROOT,check=True)

def py(*args):
    run(sys.executable,'-B',*args)

def proof_and_examples():
    py('proofs/check.py','--reuse')
    py('examples/check.py','--cross','--lean')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full',action='store_true',help='Require Lean/Lake 4.11.0, Node.js 18+ and cc (C11). Retain the local Lake cache.')
    args=parser.parse_args()
    require(__debug__ and sys.version_info >= (3,10),'Use Python 3.10+ without -O')
    manifest()
    book()
    py('catalogue/check.py')
    py('book/Membership.py')
    if args.full:
        for tool in ('cc','lake','node'):
            require(shutil.which(tool), 'Required program missing: '+tool)
        run('node','catalogue/test.js')
        with ThreadPoolExecutor(max_workers=2) as pool:
            lean=pool.submit(proof_and_examples)
            py('survey/check.py')
            py('lab/check.py','--require-node')
            lean.result()
        print('PASS full companion check')
    else:
        py('examples/Example.py','--check')
        if shutil.which('node'):
            run('node','catalogue/test.js')
        py('lab/check.py','--quick')
        print('PASS reading check. Run with --full for the proof build and complete sweeps.')

if __name__=='__main__':
    main()
