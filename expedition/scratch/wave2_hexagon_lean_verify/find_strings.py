#!/usr/bin/env python3
"""Find string indices whose resolved names contain target substrings."""
import re, sys

STR_RE = re.compile(r'^\{"in":(\d+),"str":\{"pre":(\d+),"str":"((?:[^"\\]|\\.)*)"\}\}$')
NUM_RE = re.compile(r'^\{"in":(\d+),"num":\{"i":(-?\d+),"pre":(\d+)\}\}$')

path = sys.argv[1]
patterns = sys.argv[2:]

strings = {}
with open(path) as f:
    for line in f:
        if not line.startswith('{"in":'):
            continue
        line = line.rstrip("\n")
        m = STR_RE.match(line) or NUM_RE.match(line)
        if m:
            if m.re is STR_RE:
                strings[int(m.group(1))] = (int(m.group(2)), m.group(3))
            else:
                strings[int(m.group(1))] = (int(m.group(3)), m.group(2))
        else:
            print(f"UNPARSED string line: {line[:120]}", file=sys.stderr)

def resolve(idx, depth=0):
    if idx not in strings or depth > 300:
        return f"<str#{idx}>"
    pre, s = strings[idx]
    return (resolve(pre, depth+1) if pre else "") + s

hits = {}
for idx in strings:
    name = resolve(idx)
    for p in patterns:
        if p in name:
            hits.setdefault(p, []).append((idx, name))

for p in patterns:
    print(f"=== pattern {p!r}: {len(hits.get(p, []))} string indices")
    for idx, name in sorted(hits.get(p, []))[:40]:
        print(f"  str#{idx} = {name}")
