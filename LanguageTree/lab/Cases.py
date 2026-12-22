"""Recompute the 26 finite examples in returns.html from their inputs.

This small replay covers the four observed readers in cases.json. Routes
are ordered tuples of reader groups. These groups are labels in an explicit
route catalogue, separate from the independent measurement conditions.
"""
from functools import lru_cache
import json
from pathlib import Path
import re
import Direct

ROOT = Path(__file__).resolve().parent
TERMS = tuple(int(s, 16) for s in (ROOT / 'terms.txt').read_text(encoding='ascii').split())
KEYS = set(TERMS)


def syndrome(w):
    a = 0
    for j in range(16):
        if w & (32768 >> j):
            a ^= 16 + j
    return a


D4 = tuple(x for x in range(65536) if syndrome(x) == 0)


def xy(w):
    # A quarter turn in XY permutes the XY addresses. Forgetting Z
    # retains only the count in each pair. The least member uses 01 for 1.
    return ((w | (w >> 1)) & 0x5555) | ((w & (w << 1)) & 0xAAAA)


READERS = {"S00": Direct.s00, "S14": xy, "M01": lambda w: w, "M09": Direct.m09}


@lru_cache(maxsize=None)
def starts(slots):
    def passes(w):
        states = [w]
        for _ in range(5):
            states.append(Direct.step(states[-1]))
        return all(READERS[k](states[t]) == q for k, t, q in slots)
    return tuple(x for x in D4 if passes(x))


def pairs(w):
    """The surviving words in these particular examples all require two terms."""
    assert w and w not in KEYS
    rows = []
    for a in TERMS:
        b = a ^ w
        if a < b and b in KEYS:
            rows.extend([f"{a:04X} ⊕ {b:04X}", f"{b:04X} ⊕ {a:04X}"])
    assert rows
    return rows


def rank(index, count):
    width = (count - 1).bit_length()
    return f"{index:0{width}b}" if width else ""


def builds(q, words):
    groups = [(x, pairs(x)) for x in words]
    total = sum(len(rows) for _, rows in groups)
    offset = 0
    for x, rows in groups:
        orders = {"HRCQ": [rows], "lex": [sorted(rows)], "either": [rows, sorted(rows)]}
        for order in orders[q["sort"]]:
            for j, expr in enumerate(order):
                if q["local"] not in (None, rank(j, len(rows))):
                    continue
                if q["joint_rank"] not in (None, rank(offset + j, total)):
                    continue
                if q["expression"] in (None, expr):
                    yield x, expr
        offset += len(rows)


def route(p):
    return tuple(tuple(group) for group in p)


def display(p):
    return ' → '.join('+'.join(group) for group in p)


def agrees(p, witness):
    if witness is None:
        return True
    return len(p) == len(witness) and all(
        v is None or tuple(v) == group for v, group in zip(witness, p)
    )


def evaluate(q):
    assert q["mode"] == "order"
    words = starts(tuple(tuple(v) for v in q["readings"]))
    histories = set(builds(q, words))
    routes = {route(p) for p in q["paths"] if agrees(route(p), q["witness"])}
    if q["claim"] is None:
        state = "missing"
    else:
        claimed = route(q["claim"])
        state = ("contradicted" if claimed not in routes else
                 "agrees_with_only_route_in_scope" if len(routes) == 1 else "unconfirmed")
        if q["strict"]:
            routes &= {claimed}
    rows = {(x, expr, p) for x, expr in histories for p in routes}
    if q["links"] is not None:
        rows &= {(x, expr, route(p)) for x, expr, p in q["links"]}
    final = [sorted({r[i] for r in rows}) for i in range(3)]
    cause = ("word" if not words else "construction" if not histories else
             "route" if not routes else "link" if not rows else "none")
    return dict(id=q["id"], cases=len(rows), conflict=cause, claim=state,
                stage=[len(words), len({e for x, e in histories}), len(final[2])],
                joint=list(map(len, final)), word=[f"{x:04X}" for x in final[0][:2]],
                construction=final[1][:2], route=[display(p) for p in final[2][:2]])


def verify():
    assert len(D4) == 2048 and len(KEYS) == len(TERMS) == 185
    assert sorted(KEYS) == list(TERMS) and KEYS.issubset(D4)
    html = (ROOT / 'returns.html').read_text(encoding='utf-8')
    expected = json.loads(re.search(r'^const examples=(\[.*\]);$', html, re.M)[1])
    questions = json.loads((ROOT / "cases.json").read_text(encoding="utf-8"))
    results = [evaluate(q) for q in questions]
    assert len(expected) == len(results) == 26
    for a, b in zip(results, expected, strict=True):
        assert a == {k: b[k] for k in a}, a["id"]
    return results


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for record in verify():
        print(record['id'], record['stage'], record['joint'], record['cases'])
