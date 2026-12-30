#!/usr/bin/env python3
"""Rebuild the READY-3 Top-20 shortlist codes (H_X=[L_A|L_B], H_Z per recorded orientation)
using the launchpad's own group constructors (read-only import), and write qdist code files."""
import sys, os, json, re
LAUNCH = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..",
                                      "vibe_ready3_f4_hermitian_metacyclic_sieve"))
sys.path.insert(0, LAUNCH)
import metacyclic_sieve as MS

lib = MS.build_library()

def resolve(name):
    m = re.match(r"C_(\d+) ⋊_(\d+) C_(\d+)", name)
    if m:
        return MS.build_metacyclic(int(m.group(1)), int(m.group(3)), int(m.group(2)))
    m = re.match(r"Dic_(\d+)", name)
    if m:
        return MS.build_dicyclic(int(m.group(1)))
    m = re.match(r"(\w+) × (\w+)$", name)
    if m:
        def part(p):
            mm = re.match(r"C_(\d+)$", p)
            return MS.build_cyclic(int(mm.group(1))) if mm else lib[p]
        return MS.build_product(part(m.group(1)), part(m.group(2)), name, "")
    raise SystemExit("cannot resolve " + name)

def tup(x):
    return tuple(tup(y) for y in x) if isinstance(x, list) else x

d = json.load(open(os.path.join(LAUNCH, "metacyclic_sub200_shortlist.json")))
out = []
for e in d["shortlist"]:
    g = resolve(e["group"])
    A = [g.index[tup(x)] for x in e["A_elements"]]
    B = [g.index[tup(x)] for x in e["B_elements"]]
    n = g.n
    RX = MS.build_rows_X(g, A, B)
    if e["css_orientation"] == "H_Z=[L_{B^-1}|L_{A^-1}]":
        RZ = MS.build_rows_Z1(g, A, B)
    elif e["css_orientation"] == "H_Z=[L_B|L_A]":
        RZ = []
        for x in range(n):
            row = 0
            for b in B: row |= 1 << g.mul[g.inv[b]][x]
            for a in A: row |= 1 << (n + g.mul[g.inv[a]][x])
            RZ.append(row)
    else:
        raise SystemExit("orientation?")
    for rx in RX:
        for rz in RZ:
            if bin(rx & rz).count("1") % 2:
                raise SystemExit("not CSS " + str(e["rank"]))
    fn = f"shortlist/rank{e['rank']:02d}.code"
    with open(fn, "w") as f:
        f.write(f"{2*n} {n} {n}\n")
        for r in RX + RZ:
            sup = [i for i in range(2 * n) if (r >> i) & 1]
            f.write(f"{len(sup)} " + " ".join(map(str, sup)) + "\n")
    out.append({"rank": e["rank"], "group": e["group"], "n": 2 * n, "k_recorded": e["k_exact"],
                "w": e["w"], "components": e["tanner_components"], "file": fn})
json.dump(out, open("shortlist/index.json", "w"), indent=1)
print(len(out), "codes written")
