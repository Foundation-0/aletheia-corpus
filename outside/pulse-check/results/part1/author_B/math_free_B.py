"""Recompute author B: B06, B08 and B09/B10 parts that need no instance data from the oracle.
Run: python3 -I -B math_free_B.py   (mathlib_B.py is read and exec'd from the same folder)"""
import itertools
import json
import os
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
G = {}
exec(compile(open(os.path.join(HERE, "mathlib_B.py"), encoding="utf-8").read(), "mathlib_B.py", "exec"), G)
floor_f32_search, floor_f32_sig, sigma3 = G["floor_f32_search"], G["floor_f32_sig"], G["sigma3"]
OUT = {}


def nearest_f32(x):
    """Round to nearest binary32, ties to even significand, via the significand method."""
    x = F(x)
    lo = floor_f32_sig(x)
    if lo == x:
        return x
    # next value above: add one ulp of lo's binade (ulp from floor of x)
    n, d = x.numerator, x.denominator
    e = n.bit_length() - d.bit_length()
    if (n << max(0, -e)) < (d << max(0, e)):
        e -= 1
    ee = max(e, -126)
    ulp = F(2) ** (ee - 23)
    hi = lo + ulp
    if x - lo < hi - x:
        return lo
    if x - lo > hi - x:
        return hi
    m = lo / ulp
    return lo if int(m) % 2 == 0 else hi


# ---- B06
goldens = [F(1), F(1, 2), F(3, 4), F(2, 10), F(2004, 10000), F(2006, 10000), F(5, 10000), F(1, 2 ** 149)]
OUT["B06_goldens"] = [(str(g), str(floor_f32_search(g)), str(floor_f32_sig(g)), floor_f32_search(g) == floor_f32_sig(g)) for g in goldens]
OUT["B06_reported_goldens"] = {"2/10": "3355443/16777216", "2004/10000": "1681077/8388608",
                               "2006/10000": "6731019/33554432", "5/10000": "4294967/8589934592"}
over_nearest = 0
agree = 0
for k in range(1, 1001):
    x = F(k, 1000)
    if nearest_f32(x) > x:
        over_nearest += 1
    if floor_f32_search(x) == floor_f32_sig(x):
        agree += 1
OUT["B06_overshoot_nearest_of_1000"] = over_nearest
OUT["B06_methods_agree_of_1000"] = agree
# idempotence and deflation on the sweep
idem = all(floor_f32_sig(floor_f32_sig(F(k, 1000))) == floor_f32_sig(F(k, 1000)) and floor_f32_sig(F(k, 1000)) <= F(k, 1000) for k in range(1, 1001))
OUT["B06_deflation_idempotence"] = idem
x = F(2006, 10000)
B = F(1003, 1000)
OUT["B06_5x_eq_B"] = 5 * x == B
n1 = F(201, 1000)
OUT["B06_nearest_thousandth_5sum"] = str(5 * n1)
OUT["B06_overshoot_B"] = str(5 * n1 - B)
OUT["B06_nearest_thousandth_then_nearest_f32_5sum"] = str(5 * nearest_f32(n1))
fl = floor_f32_sig(x)
OUT["B06_floor_5sum"] = str(5 * fl)
OUT["B06_floor_slack"] = str(B - 5 * fl)
OUT["B06_floor_second_hop_idem"] = floor_f32_sig(fl) == fl
hu, hv = F(2 ** 24 + 2), F(2 ** 24 + 1)
OUT["B06_F2_witness"] = [str(floor_f32_sig(hu)), str(floor_f32_sig(hv)), str(floor_f32_sig(hu) - floor_f32_sig(hv)), str(hu - hv)]

# ---- B08 shells by parity-class enumeration (no lattice-vector loop over all of Z^8)
# extended Hamming [8,4,4]: generator rows of the standard extended Hamming code
gens = [
    [1, 1, 1, 1, 1, 1, 1, 1],
    [0, 0, 0, 0, 1, 1, 1, 1],
    [0, 0, 1, 1, 0, 0, 1, 1],
    [0, 1, 0, 1, 0, 1, 0, 1],
]
code = set()
for co in itertools.product([0, 1], repeat=4):
    w = tuple(sum(c * g[i] for c, g in zip(co, gens)) % 2 for i in range(8))
    code.add(w)
wts = sorted(sum(c) for c in code)
OUT["B08_code_size"] = len(code)
OUT["B08_weight_enumerator"] = [wts.count(i) for i in range(9)]
MAXN = 64  # sum of squares up to 4*16
even = [0] * (MAXN + 1)
odd = [0] * (MAXN + 1)
r = 0
while r * r <= MAXN:
    if r == 0:
        even[0] += 1
    elif r % 2 == 0:
        even[r * r] += 2
    else:
        odd[r * r] += 2
    r += 1


def mul(a, b):
    c = [0] * (MAXN + 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i + j > MAXN:
                    break
                c[i + j] += x * y
    return c


tot = [0] * (MAXN + 1)
for w in code:
    p = [1] + [0] * MAXN
    for bit in w:
        p = mul(p, odd if bit else even)
    tot = [a + b for a, b in zip(tot, p)]
# shell m has sum of squares 4m (norm 2m with scale 1/sqrt2)
shells = [tot[4 * m] for m in range(17)]
OUT["B08_shells_0_16"] = shells
OUT["B08_jacobi_240_sigma3"] = [1] + [240 * sigma3(m) for m in range(1, 17)]
OUT["B08_shells_match_jacobi"] = shells == [1] + [240 * sigma3(m) for m in range(1, 17)]
OUT["B08_other_sumsq_nonzero_off_4m"] = [i for i in range(MAXN + 1) if tot[i] and i % 4 != 0]
# E8^4 cumulative ball counts, m = 0..4
sh = shells[:5]
conv = [1] + [0] * 4
for _ in range(4):
    nc = [0] * 5
    for i, a in enumerate(conv):
        for j, b in enumerate(sh):
            if i + j <= 4:
                nc[i + j] += a * b
    conv = nc
cum, s = [], 0
for v in conv:
    s += v
    cum.append(s)
OUT["B08_E8x4_cumulative_0_4"] = cum
OUT["B08_roots"] = shells[1]
speed = 1 / (F(3, 10) + F(7, 10) * F(100, 183))
OUT["B08_amdahl_speedup"] = str(speed)
sg = F(1, 16)
OUT["B08_caps_2m_s2"] = [str(2 * 48 * sg * sg), str(2 * 391 * sg * sg), str(2 * 4 * sg * sg)]
OUT["B08_WHT_adjoint_factor_4096x1024_note"] = "not recomputed (no definition in report beyond the label)"
# Gram/covolume via Gaussian elimination on bases built from the code: det(C + 2Z^8) = 2^(8-k)
def det(M):
    n = len(M)
    A = [[F(x) for x in row] for row in M]
    d = F(1)
    for i in range(n):
        p = next((r for r in range(i, n) if A[r][i] != 0), None)
        if p is None:
            return F(0)
        if p != i:
            A[i], A[p] = A[p], A[i]
            d = -d
        d *= A[i][i]
        for r in range(i + 1, n):
            f = A[r][i] / A[i][i]
            for c in range(i, n):
                A[r][c] -= f * A[i][c]
    return d


def lattice_basis(code_gens):
    """Basis of C + 2Z^8 (C binary, lifted to {0,1} vectors): HNF-like via the standard trick:
    put the generator matrix in reduced echelon form over F2, then rows g_i (pivot cols) and 2e_j for non-pivot j."""
    k = len(code_gens)
    G2 = [list(r) for r in code_gens]
    piv = []
    row = 0
    for c in range(8):
        pr = next((r for r in range(row, k) if G2[r][c] == 1), None)
        if pr is None:
            continue
        G2[row], G2[pr] = G2[pr], G2[row]
        for r in range(k):
            if r != row and G2[r][c] == 1:
                G2[r] = [(a + b) % 2 for a, b in zip(G2[r], G2[row])]
        piv.append(c)
        row += 1
        if row == k:
            break
    basis = [G2[i] for i in range(row)]
    # unit vectors: 2*e_c for pivot columns are in the lattice but the lattice basis needs a triangular form:
    # use rows: for pivot column c, vector g_row; for non-pivot column c, vector 2e_c; and for pivot columns 2e_c is generated.
    B = []
    for i, c in enumerate(piv):
        B.append(basis[i])
    for c in range(8):
        if c not in piv:
            B.append([2 if j == c else 0 for j in range(8)])
    return B, len(piv)


for name, gs in (("hamming_k4", gens), ("parity_or_rep_k1", [[1] * 8])):
    Bm, k = lattice_basis(gs)
    # basis of C + 2Z^8 requires k generator rows plus 8-k vectors 2e_c; determinant of that triangular-ish set:
    dt = abs(det(Bm))
    OUT["B08_det_%s" % name] = [str(dt), k, 2 ** (8 - k)]
    gram = [[sum(a * b for a, b in zip(r1, r2)) for r2 in Bm] for r1 in Bm]
    OUT["B08_gramdet_%s" % name] = str(det(gram))
    OUT["B08_scaled_gramdet_%s" % name] = str(det(gram) / (F(2) ** 8))

print(json.dumps(OUT, sort_keys=True, indent=1))
