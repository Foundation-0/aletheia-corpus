#!/usr/bin/env python3
import re, sys

STR_RE = re.compile(r'^\{"in":(\d+),"str":\{"pre":(\d+),"str":"((?:[^"\\]|\\.)*)"\}$')
NUM_RE = re.compile(r'^\{"in":(\d+),"num":\{"i":(-?\d+),"pre":(\d+)\}$')

path = sys.argv[1]
targets = {int(x) for x in sys.argv[2:]}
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

def resolve(idx, d=0):
    if idx not in strings or d > 300:
        return f"<str#{idx}>"
    pre, s = strings[idx]
    return (resolve(pre, d+1) if pre else "") + s

for n in sorted(targets):
    print(n, "=", resolve(n))
