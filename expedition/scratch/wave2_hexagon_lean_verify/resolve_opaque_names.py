#!/usr/bin/env python3
"""Resolve names of 'opaque'-kind declarations in an export ndjson.
Handles both "str" and "num" string-table entries."""
import re, sys

ENTRY_RE = re.compile(r'^\{"in":(\d+),"(str|num)":\{(.*)\}\}$')
OPAQUE_RE = re.compile(r'^\{"opaque":\{.*"name":(\d+),"type":(\d+),"value":(\d+)\}\}$')

def main(path):
    opaque = []
    with open(path) as f:
        for line in f:
            if line.startswith('{"opaque":'):
                m = OPAQUE_RE.match(line.rstrip("\n"))
                if m:
                    opaque.append((int(m.group(1)), int(m.group(2)), int(m.group(3))))
    print(f"{path}: {len(opaque)} opaque-kind decls")

    entries = {}  # idx -> (pre, text)
    with open(path) as f:
        for line in f:
            if not line.startswith('{"in":'):
                continue
            m = ENTRY_RE.match(line.rstrip("\n"))
            if not m:
                continue
            idx, kind, body = int(m.group(1)), m.group(2), m.group(3)
            if kind == "str":
                pm = re.search(r'"pre":(\d+)', body)
                sm = re.search(r'"str":"((?:[^"\\]|\\.)*)"', body)
                pre = int(pm.group(1)) if pm else 0
                entries[idx] = (pre, sm.group(1) if sm else "")
            else:  # num
                pm = re.search(r'"pre":(\d+)', body)
                im = re.search(r'"i":(-?\d+)', body)
                pre = int(pm.group(1)) if pm else 0
                entries[idx] = (pre, im.group(1) if im else "?")
    print(f"  string-table entries: {len(entries)}")

    def resolve(idx, depth=0):
        if depth > 200 or idx not in entries:
            return f"<str#{idx}>"
        pre, s = entries[idx]
        return (resolve(pre, depth + 1) if pre else "") + s

    project_prefixes = ("ECSolve", "DLog", "Expected", "Links", "Weierstrass", "Primary", "Turing", "Gauss", "BinaryEC")
    proj = []
    for i, (n, t, v) in enumerate(opaque, 1):
        name = resolve(n)
        is_proj = any(name.startswith(p) for p in project_prefixes)
        if is_proj:
            proj.append(name)
        print(f"  {i:3d}. {name}  (type_ie={t}, value_ie={v}){'  *** PROJECT ***' if is_proj else ''}")
    print(f"  PROJECT-namespace opaque-kind: {len(proj)} -> {proj}")

main(sys.argv[1])
