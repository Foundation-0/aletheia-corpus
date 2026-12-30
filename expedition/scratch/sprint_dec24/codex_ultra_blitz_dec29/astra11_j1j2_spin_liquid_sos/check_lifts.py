"""Apply the bit-string Hamiltonian independently to every cluster basis vector."""

from pathlib import Path
import sys
from collections import defaultdict
from math import comb

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root))
import verify_handoff as v


def check(n, c):
    D = c["den"]
    edges = v.cluster_edges(n, c["coeff"], D, c["s"])
    masks = [((1 << i) | (1 << j), w) for (i, j), w in edges if w]
    diag = sum(w for m, w in masks) - 16 * c["shift"]
    count = 0
    for k in range(9) if n == 8 else (8,):
        blocks = list(v.spaces(n, k))
        v.audit_basis(n, k, blocks)
        size = 0
        for sig, vs in blocks:
            # Transpose the spatial coordinates to test each omitted partner as well.
            a, b, _, _ = sig
            rows = v.block(vs, edges, c["shift"])

            def partner(x):
                return sum(((x >> r) & 1) << (4 * (r % 4) + r // 4) for r in range(16))

            for swap in range(1 + int(n == 16 and a != b)):
                us = (
                    vs
                    if not swap
                    else [{partner(x): t for x, t in r.items()} for r in vs]
                )
                for u, row in zip(us, rows):
                    acc = defaultdict(int)
                    for x, t in u.items():
                        acc[x] += t * diag
                        for m, w in masks:
                            if (x & m).bit_count() == 1:
                                acc[x] -= 2 * w * t
                                acc[x ^ m] += 2 * w * t
                    for j, y in row.items():
                        v.need(y % len(us[j]) == 0, "integral expansion")
                        for x, t in us[j].items():
                            acc[x] -= t * (y // len(us[j]))
                    v.need(not any(acc.values()), "lifted operator identity")
                    size += 1
        v.need(size == comb(n, k), "full sector")
        count += size
    print(n, "spins", count, "exact action identities")


check(8, v.read_json((root / "lean_handoff.json").read_bytes()))
check(16, v.read_json((root / "certificate/meta.json").read_bytes())["local"])
print("PASS")
