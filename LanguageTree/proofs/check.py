"""Check the Language Tree Lean project with the Python standard library."""
import argparse
from collections import Counter
import csv
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
COUNTS = {'Prerequisite': 22, '015': 68, '016': 62, '017': 116,
          'Worked example': 60, 'Further readings': 22, 'Three returns': 68,
          'Phase': 8, 'Replay': 200, 'Appendix': 72, 'Bounds': 107,
          'Werk': 86, 'Tafel': 200, 'Bridge': 9, 'Statement': 200}
AXIOMS = {'none': 632, 'propext': 145, 'Quot.sound': 4,
          'propext, Quot.sound': 519}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run(directory, *args):
    p = subprocess.run(['lake', *args], cwd=directory, text=True, encoding='utf-8',
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout, file=sys.stderr)
        raise SystemExit(p.returncode)
    return p.stdout


def reference():
    with (ROOT / 'Register.csv').open(encoding='utf-8', newline='') as stream:
        rows = list(csv.DictReader(stream))
    names = [row['declaration'] for row in rows]
    require(len(names) == len(set(names)) == 1300, 'Registry size or uniqueness mismatch')
    require(Counter(row['group'] for row in rows) == COUNTS, 'Wrong group counts')
    require(Counter(row['axioms'] for row in rows) == AXIOMS, 'Unexpected axiom counts')
    audit = (ROOT / 'Audit.lean').read_text(encoding='utf-8')
    require(names == re.findall(r'^#print axioms (\S+)$', audit, re.M),
            'Registry does not agree with Audit.lean')
    expected = []
    lines = {}
    groups = {}
    for row in rows:
        key = row['declaration']
        name = row['file']
        if name not in lines:
            source = (ROOT / name).resolve()
            require(ROOT in source.parents and source.suffix == '.lean', 'Invalid source file')
            lines[name] = source.read_text(encoding='utf-8').splitlines()
        n = int(row['line'])
        text = lines[name]
        namespace, local = key.split('.')
        require(0 < n <= len(text) and 'namespace ' + namespace in text[:n] and
                re.match(r'(?:theorem|lemma) ' + re.escape(local) + r'(\s|$)', text[n-1]),
                f'Broken declaration reference {key} at {name}:{n}')
        groups.setdefault(namespace, set()).add(local)
        ax = row['axioms']
        suffix = 'does not depend on any axioms' if ax == 'none' else f'depends on axioms: [{ax}]'
        expected.append(f"'{key}' {suffix}")
    require(groups['Tafel'] == groups['Replay'] == groups['Statement'] and
            len(groups['Tafel']) == 200, 'Formula correspondence mismatch')
    print('PASS 1,300 distinct source references and 200 formula triples', flush=True)
    return expected


def compare(actual, expected):
    require(len(actual) == len(expected), f'Expected {len(expected)} lines, got {len(actual)}')
    for i, (found, wanted) in enumerate(zip(actual, expected), 1):
        require(found == wanted, f'Line {i} expected {wanted!r}, found {found!r}')


def verify(directory, expected):
    version = run(directory, 'env', 'lean', '--version')
    require('version 4.11.0,' in version, 'Use Lean 4.11.0 with its matching Lake.')
    print('Building Lean sources. A fresh run may take several minutes.', flush=True)
    out = run(directory, 'build')
    require('sorryAx' not in out and "uses 'sorry'" not in out,
            'Unexpected declaration with an incomplete proof')
    print('PASS Lake build. Linter warnings:', out.count('warning:'), flush=True)
    compare(run(directory, 'env', 'lean', 'Audit.lean').splitlines(), expected)
    print('PASS all declared axiom dependencies. No sorryAx or Classical.choice.', flush=True)
    compare(run(directory, 'env', 'lean', '--run', 'RunExamples.lean').splitlines(),
            [f'T{i:02d} PASS' for i in range(1, 27)])
    print('PASS 26 three-level examples', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reuse', action='store_true',
                        help='Build in place and use any existing Lake cache')
    args = parser.parse_args()
    require(shutil.which('lake'), 'Install Lean 4.11.0 and put Lake on PATH.')
    expected = reference()
    if args.reuse:
        verify(ROOT, expected)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp) / 'proofs'
            shutil.copytree(ROOT, directory,
                            ignore=shutil.ignore_patterns('.lake', '__pycache__', '*.olean', '*.ilean'))
            verify(directory, expected)


if __name__ == '__main__':
    main()
