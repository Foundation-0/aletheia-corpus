#!/usr/bin/env python3
"""Build verified Cayley tables for all NON-ABELIAN groups of order LO..HI from the
GAP-numbered permutation data (bicycle-race groups.jsonl; untrusted data, verified here).
Usage: build_gap_groups.py GROUPS_JSONL OUTDIR LO HI"""
import sys, json, os
src, out, lo, hi = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
os.makedirs(out, exist_ok=True)
idx = []
for line in open(src):
    r = json.loads(line)
    o, i = r["gap_id"]
    if not (lo <= o <= hi) or r["abelian"]:
        continue
    gens = r["generators"]; m = o
    word = {0: []}; fr = [0]
    while fr:
        nf = []
        for j in fr:
            for t, g in enumerate(gens):
                x = g[j]
                if x not in word:
                    word[x] = word[j] + [t]; nf.append(x)
        fr = nf
    if len(word) != m:
        raise SystemExit(f"gens fail {o},{i}")
    T = [[0] * m for _ in range(m)]
    for a in range(m):
        for j in range(m):
            x = a
            for t in word[j]:
                x = gens[t][x]
            T[a][j] = x
    if any(T[0][j] != j or T[j][0] != j for j in range(m)): raise SystemExit("id")
    for a in range(m):
        if sorted(T[a]) != list(range(m)): raise SystemExit("latin")
    for a in range(m):
        Ta = T[a]
        for b in range(m):
            Tab = T[Ta[b]]; Tb = T[b]
            for c in range(m):
                if Tab[c] != Ta[Tb[c]]: raise SystemExit(f"assoc {o},{i}")
    if all(T[a][b] == T[b][a] for a in range(m) for b in range(m)): raise SystemExit("abelian?")
    fn = f"sg{o:03d}_{i:03d}.tbl"
    with open(os.path.join(out, fn), "w") as f:
        f.write(f"{m}\n" + "\n".join(" ".join(map(str, row)) for row in T) + "\n")
    idx.append({"file": fn, "gap_id": [o, i], "structure": r["structure"]})
json.dump(idx, open(os.path.join(out, "index.json"), "w"), indent=0)
print(len(idx), "groups written")
