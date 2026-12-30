#!/usr/bin/env python3
"""Generate Track A Lean certificate data (TrackAData.lean) for the
[[192,12,14]] non-Abelian 2BGA CSS code over SmallGroup(96,17).

Rebuilds HX/HZ exactly as the independent Python verifier does (Cayley table
from GAP-numbered right-multiplication permutations, 2BGA construction with
a={0,1,15}, b={0,20,85}), then emits kernel-checkable certificates:

  - HX/HZ rows as 192-bit Nat masks
  - GF(2) echelon bases EX/PX, EZ/PZ with membership witnesses both ways
    (rowspace(HX) = span(EX) as sets)
  - 12 X-logicals + 12 Z-logicals with a dual witness basis (k >= 12)
  - the explicit weight-14 X and Z logicals with nontriviality witnesses

Run from lean/:  python3 gen_trackA.py [outfile]
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)


# ---------------------------------------------------------------- GF(2) utils
def rows_to_ints(rows):
    out = []
    for r in rows:
        v = 0
        for q in r:
            v ^= 1 << q
        out.append(v)
    return out


def gf2_rref(rows, n):
    """Reduced row echelon form over GF(2). Returns (echelon_rows, pivots, masks)
    where echelon_rows[i] = XOR of original rows selected by masks[i]."""
    rows = list(rows)
    masks = [1 << i for i in range(len(rows))]
    pivots = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, len(rows)):
            if (rows[i] >> c) & 1:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        masks[r], masks[piv] = masks[piv], masks[r]
        for i in range(len(rows)):
            if i != r and ((rows[i] >> c) & 1):
                rows[i] ^= rows[r]
                masks[i] ^= masks[r]
        pivots.append(c)
        r += 1
        if r == len(rows):
            break
    keep = [i for i in range(len(rows)) if rows[i]]
    return [rows[i] for i in keep], [pivots[i] for i in keep], [masks[i] for i in keep]


def gf2_solve(rows, rhs, n):
    """Solve sum c_i * rows[i] = rhs over GF(2); returns coefficient mask or None."""
    aug = list(rows) + [rhs]
    masks = [1 << i for i in range(len(rows))] + [0]
    r = 0
    piv_col_of_row = {}
    for c in range(n):
        piv = None
        for i in range(r, len(aug)):
            if (aug[i] >> c) & 1:
                piv = i
                break
        if piv is None:
            continue
        aug[r], aug[piv] = aug[piv], aug[r]
        masks[r], masks[piv] = masks[piv], masks[r]
        for i in range(len(aug)):
            if i != r and ((aug[i] >> c) & 1):
                aug[i] ^= aug[r]
                masks[i] ^= masks[r]
        piv_col_of_row[r] = c
        r += 1
    # check consistency and read off solution
    for i in range(r, len(aug)):
        if aug[i]:
            return None
    sol = 0
    for i in range(r):
        if (aug[i] >> n) & 1 if n < 64 else False:
            pass
    # rhs bit is stored... we appended rhs as a row, not augmented column.
    # Redo properly below.
    return None


def solve_combination(basis, target, n):
    """Find c with XOR of basis[i] for bits i of c equal to target.
    Gaussian elimination on the basis vectors; returns mask or None."""
    rows = list(basis)
    masks = [1 << i for i in range(len(rows))]
    t = target
    tm = 0
    r = 0
    used = []
    for c in range(n):
        piv = None
        for i in range(r, len(rows)):
            if (rows[i] >> c) & 1:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        masks[r], masks[piv] = masks[piv], masks[r]
        for i in range(len(rows)):
            if i != r and ((rows[i] >> c) & 1):
                rows[i] ^= rows[r]
                masks[i] ^= masks[r]
        used.append(r)
        r += 1
    # now rows[0..r) are reduced; eliminate target
    for i in range(r):
        c = (rows[i] & -rows[i]).bit_length() - 1
        if (t >> c) & 1:
            t ^= rows[i]
            tm ^= masks[i]
    if t:
        return None
    return tm


def kernel_basis(rows, n):
    """Basis of {z : dot(r, z) = 0 for all rows r} over GF(2)^n."""
    ech, pivots, _ = gf2_rref(rows, n)
    pivset = set(pivots)
    basis = []
    for q in range(n):
        if q in pivset:
            continue
        # fundamental vector: bit q set, plus pivot bits to zero all echelon rows
        v = 1 << q
        for e, p in zip(ech, pivots):
            if (e >> q) & 1:
                v ^= 1 << p
        # verify
        for e in ech:
            assert bin(e & v).count("1") % 2 == 0
        basis.append(v)
    return basis


def dot(a, b):
    return bin(a & b).count("1") % 2


# ---------------------------------------------------------------- group / code
def table_from_right_perms(gens, m):
    word = {0: []}
    fr = [0]
    while fr:
        nf = []
        for j in fr:
            for t, g in enumerate(gens):
                x = g[j]
                if x not in word:
                    word[x] = word[j] + [t]
                    nf.append(x)
        fr = nf
    assert len(word) == m
    T = [[0] * m for _ in range(m)]
    for i in range(m):
        for j in range(m):
            x = i
            for t in word[j]:
                x = gens[t][x]
            T[i][j] = x
    return T


def bga_rows(T, a, b):
    m = len(T)
    inv = [T[g].index(0) for g in range(m)]
    HX, HZ = [], []
    for g in range(m):
        HX.append(sorted([T[inv[s]][g] for s in a]) + sorted([m + T[g][inv[s]] for s in b]))
        HZ.append(sorted([T[g][s] for s in b]) + sorted([m + T[s][g] for s in a]))
    return HX, HZ


def main():
    out_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "TrackAData.lean")
    gl = [json.loads(l) for l in open(os.path.join(ROOT, "trackA/lit/groups_96_12_17.jsonl"))]
    G = {tuple(r["gap_id"]): r for r in gl}
    T = table_from_right_perms(G[(96, 17)]["generators"], 96)
    a, b = [0, 1, 15], [0, 20, 85]
    HX, HZ = bga_rows(T, a, b)
    n = 192
    X = rows_to_ints(HX)
    Z = rows_to_ints(HZ)
    # sanity: CSS orthogonality, weights
    for x in X:
        for z in Z:
            assert dot(x, z) == 0
    assert all(bin(v).count("1") == 6 for v in X + Z)

    # echelon certificates both directions
    EX, PX, EMX = gf2_rref(X, n)   # echelon rows, pivots, masks over original rows
    EZ, PZ, EMZ = gf2_rref(Z, n)
    assert len(EX) == 90 and len(EZ) == 90, (len(EX), len(EZ))
    # every original row as combination of echelon rows
    Xback = [solve_combination(EX, x, n) for x in X]
    Zback = [solve_combination(EZ, z, n) for z in Z]
    assert all(m is not None for m in Xback + Zback)

    # logicals: kernel bases
    KX = kernel_basis(X, n)   # ker(HX): z with dot(x, z)=0
    KZ = kernel_basis(Z, n)   # ker(HZ)
    assert len(KX) == 102 and len(KZ) == 102, (len(KX), len(KZ))

    # 12 X-logicals: KZ vectors independent mod rowspace(HX)
    # row-reduce [EX ; KZ] and keep KZ vectors that add new pivots
    stacked = list(EX) + list(KZ)
    ech_s, piv_s, masks_s = gf2_rref(stacked, n)
    # masks_s index into stacked; a KZ vector survives if its mask has a bit >= len(EX)
    # simpler: recompute which KZ vectors are outside span(EX)
    logX = []
    cur = list(EX)
    for v in KZ:
        if solve_combination(cur, v, n) is None:
            logX.append(v)
            cur.append(v)
        if len(logX) == 12:
            break
    assert len(logX) == 12
    # 12 Z-logicals: KX vectors independent mod rowspace(HZ)
    logZ = []
    cur = list(EZ)
    for v in KX:
        if solve_combination(cur, v, n) is None:
            logZ.append(v)
            cur.append(v)
        if len(logZ) == 12:
            break
    assert len(logZ) == 12

    # dual witnesses: z_j in ker(HX) with dot(logX_i, z_j) = delta_ij
    # solve over KX basis coefficients
    dualZ = []
    for j in range(12):
        target = [1 if i == j else 0 for i in range(12)]
        # find coefficients c over KX with dot(logX_i, sum c_k KX_k) = target_i
        # build linear system: rows = KX basis vectors, unknowns c_k;
        # equations: for each i: sum_k c_k * dot(logX_i, KX_k) = target_i
        # solve by Gaussian elimination on the 12 x 102 system
        M = [[dot(logX[i], KX[k]) for k in range(len(KX))] + [target[i]] for i in range(12)]
        # eliminate
        rr = 0
        piv_cols = []
        for c in range(len(KX)):
            piv = None
            for i in range(rr, 12):
                if M[i][c]:
                    piv = i
                    break
            if piv is None:
                continue
            M[rr], M[piv] = M[piv], M[rr]
            for i in range(12):
                if i != rr and M[i][c]:
                    M[i] = [x ^ y for x, y in zip(M[i], M[rr])]
            piv_cols.append(c)
            rr += 1
        assert rr == 12, "dual system not full rank"
        coef = [0] * len(KX)
        for i, c in enumerate(piv_cols):
            coef[c] = M[i][len(KX)]
        z = 0
        for k in range(len(KX)):
            if coef[k]:
                z ^= KX[k]
        # verify
        for i in range(12):
            assert dot(logX[i], z) == (1 if i == j else 0)
        for x in X:
            assert dot(x, z) == 0
        dualZ.append(z)
    # dual witnesses for Z-logicals: w_j in ker(HZ) with dot(logZ_i, w_j) = delta_ij
    dualX = []
    for j in range(12):
        target = [1 if i == j else 0 for i in range(12)]
        M = [[dot(logZ[i], KZ[k]) for k in range(len(KZ))] + [target[i]] for i in range(12)]
        rr = 0
        piv_cols = []
        for c in range(len(KZ)):
            piv = None
            for i in range(rr, 12):
                if M[i][c]:
                    piv = i
                    break
            if piv is None:
                continue
            M[rr], M[piv] = M[piv], M[rr]
            for i in range(12):
                if i != rr and M[i][c]:
                    M[i] = [x ^ y for x, y in zip(M[i], M[rr])]
            piv_cols.append(c)
            rr += 1
        assert rr == 12
        coef = [0] * len(KZ)
        for i, c in enumerate(piv_cols):
            coef[c] = M[i][len(KZ)]
        w = 0
        for k in range(len(KZ)):
            if coef[k]:
                w ^= KZ[k]
        for i in range(12):
            assert dot(logZ[i], w) == (1 if i == j else 0)
        for z in Z:
            assert dot(z, w) == 0
        dualX.append(w)

    # weight-14 logicals from the engine record
    eng = json.load(open(os.path.join(ROOT, "trackA/lit/sg96_17_k12.qdist.json")))
    vX = 0
    for q in eng["logical_X"]:
        vX ^= 1 << q
    vZ = 0
    for q in eng["logical_Z"]:
        vZ ^= 1 << q
    assert bin(vX).count("1") == 14 and bin(vZ).count("1") == 14
    # vX in ker(HZ), not in rowspace(HX): witness zX in ker(HX) with dot(vX, zX)=1
    assert all(dot(vX, z) == 0 for z in Z)
    assert all(dot(vZ, x) == 0 for x in X)
    zX = None
    for cand in KX:
        if dot(vX, cand) == 1:
            zX = cand
            break
    assert zX is not None
    assert solve_combination(EX, vX, n) is None  # truly outside rowspace(HX)
    wZ = None
    for cand in KZ:
        if dot(vZ, cand) == 1:
            wZ = cand
            break
    assert wZ is not None
    assert solve_combination(EZ, vZ, n) is None

    # verify the lowBit witness scheme used by TrackA.lean:
    # witX m = xorMask dualZ12 (lowBit m) satisfies dot(xorMask logX12 m, witX m) = 1
    # for every 0 < m < 4096 (and the mirrored Z scheme).
    def xor_mask(rows, m):
        v = 0
        i = 0
        while m:
            if m & 1:
                v ^= rows[i]
            m >>= 1
            i += 1
        return v

    def low_bit(m):
        return m & (m ^ (m - 1))

    for m in range(1, 4096):
        w = xor_mask(logX, m)
        z = xor_mask(dualZ, low_bit(m))
        assert dot(w, z) == 1, f"witX scheme fails at m={m}"
        assert all(dot(x, z) == 0 for x in X), f"witX not in ker(HX) at m={m}"
        w2 = xor_mask(logZ, m)
        z2 = xor_mask(dualX, low_bit(m))
        assert dot(w2, z2) == 1, f"witZ scheme fails at m={m}"
        assert all(dot(z, z2) == 0 for z in Z), f"witZ not in ker(HZ) at m={m}"

    # ---------------------------------------------------------------- emit Lean
    L = []
    L.append("import LibPart\n")
    L.append("/-!")
    L.append("Certificate data for the [[192,12,14]] weight-6 CSS code over the")
    L.append("non-Abelian group SmallGroup(96,17) (2BGA construction, a={0,1,15},")
    L.append("b={0,20,85}), generated from the same reconstruction the independent")
    L.append("zero-float Python verifier checks.  All statements about this data are")
    L.append("kernel-checked in TrackA.lean by `decide +kernel`.")
    L.append("-/\n")

    def emit_list(name, vals):
        L.append(f"def {name} : List Nat := [")
        for i in range(0, len(vals), 4):
            L.append("  " + ", ".join(str(v) for v in vals[i:i + 4]) + ",")
        L.append("  ]\n")

    def emit_pairs(name, pairs):
        L.append(f"def {name} : List (Nat × Nat) := [")
        for i in range(0, len(pairs), 2):
            chunk = ", ".join(f"({a}, {b})" for a, b in pairs[i:i + 2])
            L.append("  " + chunk + ",")
        L.append("  ]\n")

    # rows as (row, mask-over-echelon) pairs; the plain row lists are derived
    emit_pairs("hxBackPairs", list(zip(X, Xback)))
    emit_pairs("hzBackPairs", list(zip(Z, Zback)))
    L.append("def hxRows : List Nat := hxBackPairs.map Prod.fst\n")
    L.append("def hzRows : List Nat := hzBackPairs.map Prod.fst\n")
    # echelon rows as (row, mask-over-original-rows) pairs
    emit_pairs("echXPairs", list(zip(EX, EMX)))
    emit_pairs("echZPairs", list(zip(EZ, EMZ)))
    L.append("def echX : List Nat := echXPairs.map Prod.fst\n")
    L.append("def echZ : List Nat := echZPairs.map Prod.fst\n")
    emit_list("pivX", PX)
    emit_list("pivZ", PZ)
    emit_list("logX12", logX)
    emit_list("logZ12", logZ)
    emit_list("dualZ12", dualZ)    # dualZ12 j in ker(HX), dot(logX12 i, dualZ12 j) = delta
    emit_list("dualX12", dualX)    # dualX12 j in ker(HZ), dot(logZ12 i, dualX12 j) = delta
    L.append(f"def witX14 : Nat := {vX}\n")
    L.append(f"def witZ14 : Nat := {vZ}\n")
    L.append(f"def witX14z : Nat := {zX}\n")   # in ker(HX), dot(witX14, witX14z) = true
    L.append(f"def witZ14z : Nat := {wZ}\n")   # in ker(HZ), dot(witZ14, witZ14z) = true
    with open(out_path, "w") as f:
        f.write("\n".join(L))
    print(f"wrote {out_path}")
    print(f"rank HX = {len(EX)}, rank HZ = {len(EZ)}, k = {n - len(EX) - len(EZ)}")
    print(f"logicals: {len(logX)} X + {len(logZ)} Z with dual witnesses")


if __name__ == "__main__":
    main()
