"""Reproduce the three activities with Python 3.10+ and optionally Node.js."""
import argparse
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O to keep the arithmetic checks active.")
sys.dont_write_bytecode = True

import Direct
import Joint
import Cases

ROOT = Path(__file__).resolve().parent


def activities():
    entries = ("index", "returns", "measurements")
    for name in entries:
        page = (ROOT / (name + ".html")).read_text(encoding="utf-8")
        assert 'lang="en"' in page and 'lang="de"' in page
        assert set(re.findall(r'href="([a-z]+)\.html"', page)) == set(entries)
        assert not re.search(r'(?:src|href)="(?:https?:)?//', page)
    print("PASS 3 linked offline pages", flush=True)
    records = Cases.verify()
    print(f"PASS {len(records)} examples, {sum(x['cases'] for x in records)} compatible triples", flush=True)
    assert Direct.profile(0x033F) == ((0x033F, 0x3333, 0x3F03)*2, (1, 1, 0x104)*2)
    assert Direct.rotate(Direct.profile(0x033F), 2) == Direct.profile(0x3F0C)
    assert Direct.tag(0x033F) == 3
    r, k = Joint.six(0x033F)
    assert (r, k) == ((0x3F03, 0x033F, 1, 1, 4, 1), 2)
    assert Joint.inverse(r, k) == 0x033F
    print("PASS 033F, phase shift, phase-0 and phase-2 selectors", flush=True)
    return entries



def early_changes():
    """Each of the three alternate selectors is tried once at every word."""
    from collections import Counter, defaultdict
    groups = defaultdict(dict)
    for w in range(Direct.N):
        fields, tag = Joint.six(w, "early")
        assert tag not in groups[fields]
        groups[fields][tag] = w
    assert len(groups) == 58564
    assert Counter(map(len, groups.values())) == {1: 51984, 2: 6384, 4: 196}
    assert groups[(0x3F03, 0x033F, 1, 1, 4, 1)] == {2: 0x033F, 0: 0x035F}
    changed = rejected = 0
    for fields, tags in groups.items():
        for correct in tags:
            for alternative in range(4):
                if alternative == correct:
                    continue
                try:
                    other = Joint.inverse(fields, alternative, "early")
                except ValueError:
                    assert alternative not in tags
                    rejected += 1
                else:
                    assert other == tags[alternative] and other != tags[correct]
                    changed += 1
    assert changed == sum(len(v) * (len(v) - 1) for v in groups.values())
    assert (changed, rejected) == (15120, 181488)
    print("PASS early groups 51984 singles, 6384 pairs, 196 quartets", flush=True)
    print("PASS early selectors 15120 alternate words and 181488 rejections", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true", help="omit the exhaustive Python sweeps")
    parser.add_argument("--require-node", action="store_true", help="fail if Node.js is unavailable")
    args = parser.parse_args()
    entries = activities()
    if shutil.which("node"):
        for stem in entries:
            subprocess.run(["node", f"tests/{stem}.js", f"{stem}.html"], check=True, cwd=ROOT)
    elif args.require_node:
        raise RuntimeError("Node.js is required by --require-node")
    else:
        print("SKIP HTML controls and JavaScript checks. Install Node.js to include them.")
    if not args.quick:
        joint = Joint.test()
        assert all(r["classes"] == 58564 for r in joint.values())
        print("PASS 131072 six-slot returns for both formats", flush=True)
        early_changes()
        direct = Direct.audit()
        assert direct["changed_selectors_on_full_rows"] == {"rejected": 193008, "other_valid_word": 3600}
        print("PASS 655360 phase-aware returns and 196608 deliberate selector changes", flush=True)


if __name__ == "__main__":
    main()
