#!/usr/bin/env python3
"""Rebuild a group's Cayley table from right-multiplication permutation generators
(element 0 = identity; gen s: j -> index(e_j * s)), verify group axioms, and write
(1) a .tbl file and (2) a 2BGA code file H_X=(L(a)|R(b)), H_Z=(R(b)^T|L(a)^T).
Usage: build_from_perm.py GROUPS_JSONL ORDER ID A(comma,0-based) B(comma,0-based) OUTPREFIX"""
import sys, json
src, order, gid, A, B, pre = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5], sys.argv[6]
rec = None
for line in open(src):
    r = json.loads(line)
    if r["gap_id"] == [order, gid]:
        rec = r
if rec is None:
    raise SystemExit("group not found")
gens = rec["generators"]
m = order
# BFS words: word[j] = list of generator indices with e_0 * s_w1 * s_w2 ... = e_j
word = {0: []}
fr = [0]
while fr:
    nf = []
    for j in fr:
        for t, g in enumerate(gens):
            x = g[j]
            if x not in word:
                word[x] = word[j] + [t]; nf.append(x)
    fr = nf
if len(word) != m:
    raise SystemExit("generators do not generate")
T = [[0] * m for _ in range(m)]
for i in range(m):
    for j in range(m):
        x = i
        for t in word[j]:
            x = gens[t][x]
        T[i][j] = x
# axioms
if any(T[0][j] != j or T[j][0] != j for j in range(m)): raise SystemExit("identity")
for i in range(m):
    if sorted(T[i]) != list(range(m)): raise SystemExit("latin")
for a in range(m):
    for b in range(m):
        ab = T[a][b]
        for c in range(m):
            if T[ab][c] != T[a][T[b][c]]: raise SystemExit("assoc")
# right-mult perms reproduce
for g in gens:
    s = g[0]
    if any(T[j][s] != g[j] for j in range(m)): raise SystemExit("gen mismatch")
inv = [T[g].index(0) for g in range(m)]
a = [int(x) for x in A.split(",")]; b = [int(x) for x in B.split(",")]
with open(pre + ".tbl", "w") as f:
    f.write(f"{m}\n" + "\n".join(" ".join(map(str, row)) for row in T) + "\n")
HX, HZ = [], []
for g in range(m):
    HX.append(sorted([T[inv[s]][g] for s in a]) + sorted([m + T[g][inv[s]] for s in b]))
    HZ.append(sorted([T[g][s] for s in b]) + sorted([m + T[s][g] for s in a]))
with open(pre + ".code", "w") as f:
    f.write(f"{2*m} {m} {m}\n")
    for row in HX + HZ:
        f.write(f"{len(row)} " + " ".join(map(str, row)) + "\n")
print(json.dumps({"order": m, "gap_id": [order, gid], "structure": rec["structure"], "a": a, "b": b,
                  "nonabelian": any(T[x][y] != T[y][x] for x in range(m) for y in range(m))}))
