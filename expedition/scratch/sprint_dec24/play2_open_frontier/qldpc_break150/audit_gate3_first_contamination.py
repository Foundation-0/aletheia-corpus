"""Check exclude.cpp's first[] contamination on real instance data.

In read(), the loop `for t in {0,1} for i in [0,m)` updates first[i] for BOTH
A row i and B row i, so first[i] = min-order qubit over A[i] ∪ B[i].
The hits-pruning rule (RESULTS.md) requires first[j] = least coordinate of the
STABILISER row (B row j) only. If min-order(A[j] ∪ B[j]) lies in A[j] \\ B[j],
the running score loses the 1-point discount that the lex argument relies on,
making the prune stricter than documented (potential false UNSAT).
"""
import json

def order(q, n, p):
    return (q + 2 * p) % n

def check(path, a_key, b_key, label):
    d = json.load(open(path))
    n, p = d["n"], d["period"]
    A, B = d[a_key], d[b_key]
    m = len(A)
    bad = []
    for j in range(m):
        au = A[j]
        bu = B[j]
        union = au + bu
        f = min(union, key=lambda q: order(q, n, p))
        fB = min(bu, key=lambda q: order(q, n, p))
        if f != fB:
            bad.append((j, f, fB, f in bu))
    print(f"{label}: rows where min-order(A[j]∪B[j]) != min-order(B[j]): {len(bad)}/{m}")
    for j, f, fB, inb in bad[:10]:
        print(f"  row {j}: union-min {f} (in B row: {inb}), B-min {fB}")
    return len(bad)

base = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_break150/deliverable/codes/"
# p127.search orientation: input = (H_X, H_Z) -> A=H_X, B=H_Z
b1 = check(base + "p127.json", "H_X", "H_Z", "p127 .search orientation (A=H_X, B=H_Z)")
# verify.py replay orientation: input = (H_Z, H_X) -> A=H_Z, B=H_X
b2 = check(base + "p127.json", "H_Z", "H_X", "p127 .replay orientation (A=H_Z, B=H_X)")

# p61 control: parse tests/p61.txt  (header: n p m z; then m rows of A, m rows of B)
raw = open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_break150/deliverable/tests/p61.txt").read().splitlines()
n, p, m, z = map(int, raw[0].split())
rows = [list(map(int, r.split())) for r in raw[1:]]
A, B = rows[:m], rows[m:]
def order61(q):
    return (q + 2 * p) % n
bad = 0
for j in range(m):
    f = min(A[j] + B[j], key=order61)
    fB = min(B[j], key=order61)
    if f != fB:
        bad += 1
        if bad <= 5:
            print(f"  p61 row {j}: union-min {f} (in B: {f in B[j]}), B-min {fB}")
print(f"p61 control (A=first file matrix, B=second): contaminated rows: {bad}/{m}")
print(f"TOTAL contaminated: p127 search={b1}, p127 replay={b2}, p61={bad}")
