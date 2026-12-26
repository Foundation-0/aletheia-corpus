#!/usr/bin/env python3
"""Compose verified F_2 matrix multiplication seed schemes for Wave-2 flip-graph hunts."""
import json
import os
import sys

SEED_DIR = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/_tmp_vec3w2/seeds"
W1_ATLAS = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ground0-vec3/theorems/frontier-math-certificates/certificates/bilinear_atlas.json"


def verify_f2(m, n, p, terms):
    errs = 0
    for i in range(m):
        for j in range(n):
            ub = 1 << (i * n + j)
            for k in range(n):
                for l in range(p):
                    vb = 1 << (k * p + l)
                    w_acc = 0
                    for u, v, w in terms:
                        if (u & ub) and (v & vb):
                            w_acc ^= w
                    exp = (1 << (i * p + l)) if j == k else 0
                    if w_acc != exp:
                        errs += 1
    return errs


def save_txt(path, m, n, p, terms):
    errs = verify_f2(m, n, p, terms)
    if errs != 0:
        raise RuntimeError(f"Seed {path} <{m},{n},{p}> R={len(terms)} failed verify errs={errs}")
    with open(path, "w") as f:
        f.write(f"{m} {n} {p} {len(terms)}\n")
        for u, v, w in terms:
            f.write(f"{u:x} {v:x} {w:x}\n")


def load_txt(path):
    with open(path) as f:
        lines = [ln.strip() for ln in f if ln.strip()]
    m, n, p, R = map(int, lines[0].split())
    terms = [tuple(int(x, 16) for x in ln.split()) for ln in lines[1:]]
    if len(terms) != R:
        raise RuntimeError("rank mismatch")
    return m, n, p, terms


def naive_scheme(m, n, p):
    terms = []
    for i in range(m):
        for j in range(n):
            for l in range(p):
                u = 1 << (i * n + j)
                v = 1 << (j * p + l)
                w = 1 << (i * p + l)
                terms.append((u, v, w))
    return terms


def transpose_mask(mask, rows, cols):
    out = 0
    for r in range(rows):
        for c in range(cols):
            if (mask >> (r * cols + c)) & 1:
                out |= 1 << (c * rows + r)
    return out


def transpose_scheme(m, n, p, terms):
    """<m,n,p> -> <p,n,m>: (U, V, W) -> (V^T, U^T, W^T)."""
    out = []
    for u, v, w in terms:
        out.append((transpose_mask(v, n, p), transpose_mask(u, m, n), transpose_mask(w, m, p)))
    return p, n, m, out


def cycle_scheme(m, n, p, terms):
    """<m,n,p> -> <n,p,m>: using trace(A B C^T) = trace(B C^T A) => A'=B (n x p), B'=C^T (p x m), C'^T=A => C'=A^T (n x m)."""
    out = []
    for u, v, w in terms:
        out.append((v, transpose_mask(w, m, p), transpose_mask(u, m, n)))
    return n, p, m, out


def permute_to(m, n, p, terms, target):
    """Find permutation of (m, n, p) matching target tuple (tm, tn, tp)."""
    # Generate all 6 S_3 elements from cycle and transpose
    cur = (m, n, p, terms)
    cands = []
    for _ in range(3):
        cands.append(cur)
        cands.append(transpose_scheme(*cur))
        cur = cycle_scheme(*cur)
    for cm, cn, cp, ct in cands:
        if (cm, cn, cp) == target:
            if verify_f2(cm, cn, cp, ct) != 0:
                raise RuntimeError("permute failed verification")
            return ct
    raise RuntimeError(f"Cannot permute {(m,n,p)} to {target}")


def stack_p(m, n, p1, t1, p2, t2):
    """<m,n,p1> + <m,n,p2> -> <m,n,p1+p2>."""
    p = p1 + p2
    out = []
    for u, v, w in t1:
        v2 = 0
        for k in range(n):
            for l in range(p1):
                if (v >> (k * p1 + l)) & 1:
                    v2 |= 1 << (k * p + l)
        w2 = 0
        for i in range(m):
            for l in range(p1):
                if (w >> (i * p1 + l)) & 1:
                    w2 |= 1 << (i * p + l)
        out.append((u, v2, w2))
    for u, v, w in t2:
        v2 = 0
        for k in range(n):
            for l in range(p2):
                if (v >> (k * p2 + l)) & 1:
                    v2 |= 1 << (k * p + (p1 + l))
        w2 = 0
        for i in range(m):
            for l in range(p2):
                if (w >> (i * p2 + l)) & 1:
                    w2 |= 1 << (i * p + (p1 + l))
        out.append((u, v2, w2))
    return m, n, p, out


def main():
    os.makedirs(SEED_DIR, exist_ok=True)
    d = json.load(open(W1_ATLAS))
    w1 = {s["name"]: (s["format"], [tuple(x) for x in s["terms_bitmask"]]) for s in d["f2_schemes"]}

    # 1. Naive <2,3,4> (R=24) -> we will flip-graph down to R=20
    save_txt(f"{SEED_DIR}/seed_234_r24.txt", 2, 3, 4, naive_scheme(2, 3, 4))

    # 2. <2,4,5> from <2,4,4>(26) + <2,4,1>(8) = 34
    _, t244 = w1["flipgraph_2x4x4_r26"]
    m, n, p, t245 = stack_p(2, 4, 4, t244, 1, naive_scheme(2, 4, 1))
    save_txt(f"{SEED_DIR}/seed_245_r34.txt", m, n, p, t245)

    # 3. <3,4,4> from W1 R=39 AND from <3,4,3>(29) + <3,4,1>(12) = 41
    _, t344 = w1["flipgraph_3x4x4_r39"]
    save_txt(f"{SEED_DIR}/seed_344_r39.txt", 3, 4, 4, t344)
    _, t334 = w1["flipgraph_3x3x4_r29"]
    t343 = permute_to(3, 3, 4, t334, (3, 4, 3))
    m, n, p, t344_alt = stack_p(3, 4, 3, t343, 1, naive_scheme(3, 4, 1))
    save_txt(f"{SEED_DIR}/seed_344_r41.txt", m, n, p, t344_alt)

    # 4. <4,4,4> from W1 R=47
    _, t444 = w1["flipgraph_4x4x4_r47"]
    save_txt(f"{SEED_DIR}/seed_444_r47.txt", 4, 4, 4, t444)

    # 5. <3,4,5> from <3,4,4>(39) + <3,4,1>(12) = 51
    m, n, p, t345_51 = stack_p(3, 4, 4, t344, 1, naive_scheme(3, 4, 1))
    save_txt(f"{SEED_DIR}/seed_345_r51.txt", m, n, p, t345_51)

    # 6. <4,4,5> from <4,4,4>(47) + <4,4,1>(16) = 63
    m, n, p, t445_63 = stack_p(4, 4, 4, t444, 1, naive_scheme(4, 4, 1))
    save_txt(f"{SEED_DIR}/seed_445_r63.txt", m, n, p, t445_63)

    # 7. <4,4,5> alt from <4,4,3>(39) + <4,4,2>(26) = 65
    t443 = permute_to(3, 4, 4, t344, (4, 4, 3))
    t442 = permute_to(2, 4, 4, t244, (4, 4, 2))
    m, n, p, t445_65 = stack_p(4, 4, 3, t443, 2, t442)
    save_txt(f"{SEED_DIR}/seed_445_r65.txt", m, n, p, t445_65)

    # 8. <4,5,5> baseline from <4,5,4>(63) + <4,5,1>(20) = 83
    t454 = permute_to(4, 4, 5, t445_63, (4, 5, 4))
    m, n, p, t455_83 = stack_p(4, 5, 4, t454, 1, naive_scheme(4, 5, 1))
    save_txt(f"{SEED_DIR}/seed_455_r83.txt", m, n, p, t455_83)

    print("ALL_SEEDS_COMPOSED_AND_VERIFIED")


if __name__ == "__main__":
    main()
