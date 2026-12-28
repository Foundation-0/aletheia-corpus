"""Blinded audit Gate 2: fully independent verification of p127.json.
Written from scratch; shares no code with the deliverable."""
import json

D = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_break150/deliverable/codes/p127.json"
d = json.load(open(D))
n = d["n"]
HX, HZ = d["H_X"], d["H_Z"]
fails = []

def chk(ok, msg):
    print(("PASS " if ok else "FAIL ") + msg)
    if not ok:
        fails.append(msg)

# dimensions
chk(n == 1270, f"n == 1270 (got {n})")
chk(len(HX) == 508, f"H_X rows == 508 (got {len(HX)})")
chk(len(HZ) == 508, f"H_Z rows == 508 (got {len(HZ)})")

# row weights and index validity
chk(all(len(r) == 8 for r in HX), "all H_X rows weight 8")
chk(all(len(r) == 8 for r in HZ), "all H_Z rows weight 8")
chk(all(0 <= q < n for r in HX + HZ for q in r), "all indices in range")
chk(all(len(set(r)) == len(r) for r in HX + HZ), "no duplicate indices in a row")

# column weights (informational)
from collections import Counter
cx = Counter(q for r in HX for q in r)
cz = Counter(q for r in HZ for q in r)
print("H_X col weight dist:", Counter(cx.values()), "cols touched:", len(cx))
print("H_Z col weight dist:", Counter(cz.values()), "cols touched:", len(cz))

# commutation H_X H_Z^T = 0 mod 2  (independent method: per-qubit parity)
zcols = [[] for _ in range(n)]
for i, r in enumerate(HZ):
    for q in r:
        zcols[q].append(i)
bad = 0
for r in HX:
    parity = [0] * len(HZ)
    for q in r:
        for i in zcols[q]:
            parity[i] ^= 1
    if any(parity):
        bad += 1
chk(bad == 0, f"H_X H_Z^T = 0 mod 2 (bad rows: {bad})")

# GF(2) rank via independent bitmask Gaussian elimination (lowest-set-bit pivoting)
def gf2_rank(rows, ncols):
    basis = {}
    for r in rows:
        v = 0
        for q in r:
            v |= 1 << q
        while v:
            b = (v & -v).bit_length() - 1
            if b in basis:
                v ^= basis[b]
            else:
                basis[b] = v
                break
    return len(basis), basis

rx, bx = gf2_rank(HX, n)
rz, bz = gf2_rank(HZ, n)
chk(rx == 508, f"rank_F2(H_X) == 508 (got {rx})")
chk(rz == 508, f"rank_F2(H_Z) == 508 (got {rz})")
k = n - rx - rz
chk(k == 254, f"k == 254 (got {k})")
chk(d["k"] == 254 and d["rank_X"] == 508 and d["rank_Z"] == 508, "json metadata consistent")

# logical witnesses
W = d["logical_witnesses"]
for name, opp, bas in (("X", HZ, bz), ("Z", HX, bx)):
    w = W[name]
    chk(len(w) == 32, f"witness {name} weight == 32 (got {len(w)})")
    chk(len(set(w)) == 32, f"witness {name} has distinct coords")
    chk(all(0 <= q < n for q in w), f"witness {name} coords in range")
    ws = set(w)
    syn = sum(1 for r in opp if len(ws.intersection(r)) % 2 == 1)
    chk(syn == 0, f"witness {name} zero syndrome vs opposite checks (bad rows: {syn})")
    # non-trivial: rank of [opposite checks ; w] must be rank+1
    r_aug, _ = gf2_rank(opp + [w], n)
    chk(r_aug == 509, f"rank([H_opp; w_{name}]) == 509 (got {r_aug})")

# X and Z witnesses overlap parity (CSS logical pair should anticommute)
chk(len(set(W["X"]) & set(W["Z"])) % 2 == 1,
    f"X/Z witnesses overlap odd (got {len(set(W['X']) & set(W['Z']))})")

# bits file consistency
bits = open(D.replace(".json", ".bits")).read().splitlines()
bx_v = [i for i, c in enumerate(bits[0].strip()) if c == "1"]
bz_v = [i for i, c in enumerate(bits[1].strip()) if c == "1"]
chk(len(bits[0].strip()) == n and len(bits[1].strip()) == n, "bits lines length 1270")
chk(sorted(bx_v) == sorted(W["X"]), "bits line 1 == X witness")
chk(sorted(bz_v) == sorted(W["Z"]), "bits line 2 == Z witness")

print()
print("TOTAL FAILURES:", len(fails))
for f in fails:
    print(" -", f)
