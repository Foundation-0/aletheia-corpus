from itertools import combinations
import sys
sys.path.insert(0, "/tmp/popper_src/studies/popper-machine")
from popper_falsifier import f2_rref, f2_nullspace, f2_enumerate_span, f2_in_rowspan

def check_css(n, hx, hz):
    for a in hx:
        for b in hz:
            if (a & b).bit_count() & 1:
                return None
    bx, px = f2_rref(hx, n)
    bz, pz = f2_rref(hz, n)
    rx, rz = len(bx), len(bz)
    k = n - rx - rz
    if rx < 1 or rz < 1 or k < 1:
        return None
    kz = f2_nullspace(bz, n)
    kx = f2_nullspace(bx, n)
    dx = min(v.bit_count() for v in f2_enumerate_span(kz)[1:] if not f2_in_rowspan(v, bx, px))
    dz = min(v.bit_count() for v in f2_enumerate_span(kx)[1:] if not f2_in_rowspan(v, bz, pz))
    return (k, dx, dz, rx, rz)

# Check n=4 exhaustively for rx=1, rz=2 (and symmetric)
best = []
for n in [4, 5]:
    nonzero = list(range(1, 1 << n))
    for u in nonzero:
        # rx = 1, bx = [u]
        kx = f2_nullspace([u], n)
        orth = [v for v in f2_enumerate_span(kx)[1:]]
        # pick rz = n - 2 vectors from orth
        rz = n - 2
        if len(orth) < rz:
            continue
        for comb in combinations(orth, rz):
            res = check_css(n, [u], list(comb))
            if res:
                k, dx, dz, rx, rz_ = res
                if 4 * dx * dz > n * n or dx + dz > n:
                    best.append((n, [u], list(comb), res))
                    if len(best) >= 5:
                        break
        if len(best) >= 5:
            break
print("Found n=4,5 rx=1:", best)

# Also check n=5, rx=2, rz=2
best2 = []
n = 5
all_nz = list(range(1, 1 << n))
for i, u1 in enumerate(all_nz):
    for u2 in all_nz[i+1:]:
        bx, _ = f2_rref([u1, u2], n)
        if len(bx) != 2:
            continue
        kx = f2_nullspace(bx, n)
        orth = f2_enumerate_span(kx)[1:]
        for a, b in combinations(orth, 2):
            res = check_css(n, bx, [a, b])
            if res:
                k, dx, dz, _, _ = res
                if 4 * dx * dz > n * n or dx + dz > n:
                    best2.append((n, bx, [a, b], res))
                    break
        if len(best2) >= 5:
            break
    if len(best2) >= 5:
        break
print("Found n=5 rx=2,rz=2:", best2)
