"""Meet-in-the-middle exact low-weight search (MacWilliams-free).

For a stabilizer check matrix, enumerate every Pauli e of weight <= d-1 with zero
syndrome by splitting sites into halves and matching syndromes. Every such e must
lie in S (k>0) or not exist (k=0, which also forbids nonzero S below d). Also
returns min weight of nonzero S among weights <= d-1 and confirms a weight-d
logical exists (k>0) / weight-d stabilizer exists (k=0) by the same search at w=d.
"""

import json
import sys
from collections import defaultdict
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, __file__.rsplit("/", 1)[0])
import auditor_recheck as AR


def site_syndromes(n, gens):
    out = []
    for s in range(n):
        bit = 1 << (n - 1 - s)
        per = []
        for lx, lz in ((1, 0), (0, 1), (1, 1)):
            mask = 0
            for gi, g in enumerate(gens):
                if AR.symp((lx * bit, lz * bit), g):
                    mask |= 1 << gi
            per.append((mask, lx * bit, lz * bit))
        out.append(per)
    return out


def half_words(sites, syn, wmax):
    for w in range(0, wmax + 1):
        for sub in combinations(sites, w):
            for letters in product(range(3), repeat=w):
                m = x = z = 0
                for s, l in zip(sub, letters):
                    e = syn[s][l]
                    m ^= e[0]
                    x |= e[1]
                    z |= e[2]
                yield w, m, x, z


def search(n, k, d, rows):
    gens = AR.parse_checks(n, rows)
    syn = site_syndromes(n, gens)
    _, basis = AR.gf2_rank([(g[0] << n) | g[1] for g in gens])
    left = list(range(n // 2))
    right = list(range(n // 2, n))
    table = defaultdict(list)
    for w, m, x, z in half_words(left, syn, d):
        table[m].append((w, x, z))
    low_logical = []
    min_s = None
    weight_d_logical = False
    weight_d_stab = False
    for w2, m, x2, z2 in half_words(right, syn, d):
        for w1, x1, z1 in table.get(m, ()):
            w = w1 + w2
            if w == 0 or w > d:
                continue
            v = ((x1 | x2) << n) | (z1 | z2)
            inS = AR.in_span(basis, v)
            if w < d:
                if inS:
                    min_s = w if min_s is None else min(min_s, w)
                else:
                    low_logical.append(w)
            else:
                if inS:
                    weight_d_stab = True
                else:
                    weight_d_logical = True
    return low_logical, min_s, weight_d_logical, weight_d_stab


def main():
    snap = Path(sys.argv[1])
    for cid in sys.argv[2:]:
        c = json.loads((snap / "certificates" / (cid + ".json")).read_bytes())
        n, k, d = c["n"], c["k"], c["d"]
        low, min_s, wl, ws = search(n, k, d, c["proof"]["rows"])
        if k == 0:
            ok = (not low) and min_s is None and ws
            exact = "weight-d stabilizer found" if ws else "NO weight-d element"
        else:
            ok = (not low) and wl
            exact = "weight-d logical found" if wl else "NO weight-d logical"
        purity = f"minS<d at {min_s}" if min_s is not None else "no nonzero S below d"
        stated = c["proof"]["minS"]
        cons = (min_s == stated) if min_s is not None else (stated >= d)
        print(f"{cid}: n={n} k={k} d={d} low-weight N\\S elements={len(low)} {exact}; {purity}; minS file={stated} consistent={cons} -> {'PASS' if ok and cons else 'FAIL'}")


if __name__ == "__main__":
    main()
