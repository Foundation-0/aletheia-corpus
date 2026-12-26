#!/usr/bin/env python3
"""Render specific expr indices from solve.ndjson."""
import json, re, sys

STR_RE = re.compile(r'^\{"in":(\d+),"str":\{"pre":(\d+),"str":"((?:[^"\\]|\\.)*)"\}\}$')
NUM_RE = re.compile(r'^\{"in":(\d+),"num":\{"i":(-?\d+),"pre":(\d+)\}\}$')
IE_FIRST = re.compile(r'^\{"ie":(\d+),')
IE_LAST = re.compile(r',"ie":(\d+)\}$')

path = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_lean_verify/verify_output/artifacts/solve.ndjson"
targets = {int(x) for x in sys.argv[1:]}

strings = {}
exprs = {}
with open(path) as f:
    for line in f:
        line = line.rstrip("\n")
        if line.startswith('{"in":'):
            m = STR_RE.match(line) or NUM_RE.match(line)
            if m:
                if m.re is STR_RE:
                    strings[int(m.group(1))] = (int(m.group(2)), m.group(3))
                else:
                    strings[int(m.group(1))] = (int(m.group(3)), m.group(2))
        elif '"ie":' in line:
            m = IE_FIRST.match(line) or IE_LAST.search(line)
            if m and int(m.group(1)) in targets:
                exprs[int(m.group(1))] = line

def get_str(idx, depth=0):
    if idx not in strings or depth > 300:
        return f"<str#{idx}>"
    pre, s = strings[idx]
    return (get_str(pre, depth+1) if pre else "") + s

def render(ie, depth=0):
    if ie not in exprs and ie not in ALL:
        return f"<ie#{ie}>"
    e = json.loads(ALL[ie]) if ie in ALL else json.loads(exprs[ie])
    if 'sort' in e: return f"Sort({e['sort']})"
    if 'bvar' in e: return f"bvar{e['bvar']}"
    if 'const' in e: return get_str(e['const']['name'])
    if 'app' in e:
        return f"({render(e['app']['fn'], depth+1)} {render(e['app']['arg'], depth+1)})"
    if 'forallE' in e:
        fe = e['forallE']
        return f"∀ {get_str(fe.get('name'))}: {render(fe.get('type'), depth+1)}, {render(fe.get('body'), depth+1)}"
    if 'lam' in e:
        la = e['lam']
        return f"fun {get_str(la.get('name'))} => {render(la.get('body'), depth+1)}"
    if 'letE' in e:
        le = e['letE']
        return f"let {get_str(le.get('name'))} := {render(le.get('value'), depth+1)}; {render(le.get('body'), depth+1)}"
    if 'lit' in e: return f"lit({e['lit']})"
    return f"<ie#{ie}:{list(e.keys())}>"

# second pass not needed; but render may need other exprs -> do full expr collection for closure
# simpler: collect ALL exprs this time (we already passed once); redo pass storing all exprs
ALL = {}
with open(path) as f:
    for line in f:
        line = line.rstrip("\n")
        if '"ie":' in line and not line.startswith('{"in":'):
            m = IE_FIRST.match(line) or IE_LAST.search(line)
            if m:
                ALL[int(m.group(1))] = line

for t in sorted(targets):
    print(f"ie#{t} = {render(t)}")
