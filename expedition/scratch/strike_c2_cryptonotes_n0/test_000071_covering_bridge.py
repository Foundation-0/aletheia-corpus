#!/usr/bin/env python3
"""
test_000071_covering_bridge.py — N0 kill gate for anthropics/crypto-notes note 000071
("Public-key encryption from worst-case lattice decoding with a sublinear gap",
notes/000071-pke-from-sublinear-gap-bdd, commit a9d52cd).

What the note claims (extracted from README.md and lean/LatticeGap/Statements.lean):
  * gap(n) = 3 * n^(3/4)  (exact constant in `def gap`).
  * Core observation "small numbers have a random ratio": for prime q, f,g uniform in
    [-B,B] (g != 0), the ratio f/g mod q is nearly uniform once B is a few times sqrt(q),
    even though f and g themselves miss most residues.  README figure receipt: at
    q = 1009, B = 100 the central box holds exactly 40, 38, 40 pairs for ratios
    137, 582, 867.
  * Public key A = -F * G^{-1} mod q (matrix ratio of two stacked equation blocks).
  * Proof operating point (Theorem 10.1 / RatioIsUniform / DistinguisherDecodes):
    q >= 2^n prime, Gaussian width s >= sqrt(q)/0.99, smoothing error 2^(-n/50),
    ratio closeness 2^(-n/55), key O(n^3) bits, ciphertext O(l*n^2),
    decryption failure exp(-l/8), distinguisher advantage eps >= 2^(-n/100),
    GapSVP factor C*n^(5/4)/sqrt(log2 n), uniqueSVP/decoding 3.25*n^(3/4).
  * README admits: "Our guarantee is asymptotic... The small moduli used in practice
    fall outside the proof."

Kill gate (SiliQuant / Weft bridge): does the A = -F G^{-1} covering-radius /
quantization-error operator give a genuine finite-dimension quantization gain at
realistic LLM group sizes d in {8,16,32,64,128} vs cubic / E8 baselines — or is
there a concrete finite-d crossover obstruction?

R4 3-mode clean: runs under `python3 -I -B`, `python3 -I -O -B`,
`python3 -I -B -W error`.  Zero bare `assert` statements: every check goes through
check(), failures are collected and reported, exit code != 0 if any check fails.
Stdlib only (exact integer / Fraction arithmetic); deterministic (fixed seeds).
"""

import math
import random
import sys
from fractions import Fraction

FAILURES = []
RECEIPTS = []


def check(cond, msg):
    """R4-compliant check: no bare asserts; record and report."""
    if cond:
        RECEIPTS.append("PASS  " + msg)
    else:
        FAILURES.append("FAIL  " + msg)
        RECEIPTS.append("FAIL  " + msg)


def receipt(msg):
    RECEIPTS.append("INFO  " + msg)


def is_prime(q):
    if q < 2:
        return False
    if q % 2 == 0:
        return q == 2
    r = math.isqrt(q)
    for p in range(3, r + 1, 2):
        if q % p == 0:
            return False
    return True


def inv_mod(g, q):
    return pow(g % q, -1, q)


# ---------------------------------------------------------------------------
# Part 1 — scalar ratio uniformity, EXACT enumeration (the note's core observation)
# ---------------------------------------------------------------------------

def ratio_distribution(q, B):
    """Exact distribution of r = f * g^{-1} mod q over all (f,g) in [-B,B]^2, g != 0.

    Returns (counts list of length q, total pairs)."""
    counts = [0] * q
    total = 0
    for g in range(-B, B + 1):
        if g == 0:
            continue
        gi = inv_mod(g, q)
        for f in range(-B, B + 1):
            counts[(f * gi) % q] += 1
            total += 1
    return counts, total


def tv_from_uniform(counts, total, q):
    """Exact total-variation distance to uniform over Z_q, as a Fraction."""
    tv = Fraction(0)
    for c in counts:
        p = Fraction(c, total)
        d = p - Fraction(1, q)
        tv += d if d >= 0 else -d
    return tv / 2


def part1_scalar_ratio():
    receipt("--- Part 1: scalar ratio uniformity (exact enumeration) ---")

    # 1a. README figure receipt: q=1009, B=100, ratios 137/582/867 hold 40/38/40 pairs.
    q, B = 1009, 100
    check(is_prime(q), "q=1009 is prime")
    counts, total = ratio_distribution(q, B)
    check(total == 201 * 200, f"q=1009,B=100: total pairs = {total} (expect 201*200=40200)")
    for r, expect in ((137, 40), (582, 38), (867, 40)):
        check(counts[r] == expect,
              f"README figure receipt: box [-100,100]^2 holds {counts[r]} pairs with ratio {r} "
              f"(README claims {expect})")
    uniform_expect = Fraction(total, q)
    receipt(f"q=1009,B=100: uniform-expectation per residue = {float(uniform_expect):.4f} pairs; "
            f"measured min/max = {min(counts)}/{max(counts)}")
    tv = tv_from_uniform(counts, total, q)
    receipt(f"q=1009,B=100 (B/sqrt(q)={B / math.sqrt(q):.3f}): exact TV(ratio, uniform) = {float(tv):.6f}")
    check(float(tv) < 0.05, f"q=1009,B=100: TV = {float(tv):.4f} < 0.05 (ratio 'nearly uniform' at B ~= sqrt(q))")

    # 1b. Each part misses most residues (README: 'misses four fifths').
    box = 2 * B + 1
    receipt(f"q=1009,B=100: box covers {box}/{q} = {box / q:.4f} of residues (README: misses four fifths)")
    check(abs(box / q - 0.2) < 0.01, "box covers ~1/5 of residues at q=1009,B=100")

    # 1c. Scaling law: TV vs B = c*sqrt(q).  Note claims parts 'as small as a few times sqrt(q)'.
    receipt("scaling of exact TV with B = c*sqrt(q):")
    for q in (251, 1009, 4093):
        check(is_prime(q), f"q={q} prime")
        row = []
        for c in (0.5, 1.0, 2.0, 3.0, 4.0, 6.0):
            B = max(1, int(round(c * math.sqrt(q))))
            counts, total = ratio_distribution(q, B)
            tv = float(tv_from_uniform(counts, total, q))
            row.append((c, B, tv))
        receipt(f"  q={q}: " + "  ".join(f"c={c}:B={B}:TV={tv:.4f}" for c, B, tv in row))
        tvs = [tv for _, _, tv in row]
        check(tvs[-1] < tvs[0], f"q={q}: TV decreases from c=0.5 to c=6 ({tvs[0]:.4f} -> {tvs[-1]:.4f})")
        check(tvs[-1] < 0.05, f"q={q}: TV at c=6 (B={row[-1][1]} ~= 6*sqrt(q)) = {tvs[-1]:.4f} < 0.05")


# ---------------------------------------------------------------------------
# Part 2 — matrix ratio A = -F G^{-1} mod q (the actual public-key operator)
# ---------------------------------------------------------------------------

def mat_mul_mod(A, B, q):
    n = len(A)
    m = len(B[0])
    k = len(B)
    C = [[0] * m for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Ci = C[i]
        for kk in range(k):
            a = Ai[kk]
            if a:
                Bk = B[kk]
                for j in range(m):
                    Ci[j] = (Ci[j] + a * Bk[j]) % q
    return C


def mat_inv_mod(G, q):
    """Inverse of square matrix G mod prime q, or None if singular (Gauss-Jordan)."""
    n = len(G)
    M = [row[:] + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(G)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] % q:
                piv = r
                break
        if piv is None:
            return None
        M[col], M[piv] = M[piv], M[col]
        inv = inv_mod(M[col][col], q)
        M[col] = [(x * inv) % q for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] % q:
                factor = M[r][col]
                M[r] = [(a - factor * b) % q for a, b in zip(M[r], M[col])]
    return [row[n:] for row in M]


def part2_matrix_ratio():
    receipt("--- Part 2: matrix ratio A = -F G^{-1} mod q (Monte Carlo, fixed seed) ---")
    rng = random.Random(20261222)
    n = 2
    for q, c in ((101, 1.0), (101, 2.0), (251, 1.0), (251, 2.0)):
        B = max(1, int(round(c * math.sqrt(q))))
        N = 4000
        invertible = 0
        entry_counts = [[0] * q for _ in range(n * n)]
        seen = set()
        for _ in range(N):
            F = [[rng.randint(-B, B) for _ in range(n)] for _ in range(n)]
            G = [[rng.randint(-B, B) for _ in range(n)] for _ in range(n)]
            Gi = mat_inv_mod(G, q)
            if Gi is None:
                continue
            invertible += 1
            A = mat_mul_mod(F, Gi, q)
            A = [[(-x) % q for x in row] for row in A]
            flat = tuple(x for row in A for x in row)
            seen.add(flat)
            for idx, x in enumerate(flat):
                entry_counts[idx][x] += 1
        p_inv = invertible / N
        # marginal TV of each entry vs uniform over Z_q
        tvs = []
        for idx in range(n * n):
            tot = sum(entry_counts[idx])
            if tot == 0:
                continue
            tv = 0.0
            for x in range(q):
                d = entry_counts[idx][x] / tot - 1.0 / q
                tv += abs(d)
            tvs.append(tv / 2)
        max_tv = max(tvs) if tvs else float("nan")
        receipt(f"q={q}, B={B} (c={c}, B/sqrt(q)={B / math.sqrt(q):.2f}), n={n}: "
                f"P(G invertible)={p_inv:.4f}, distinct A={len(seen)}/{invertible}, "
                f"max entry-marginal TV={max_tv:.4f}")
        check(p_inv > 0.5, f"q={q},B={B}: P(G invertible mod q) = {p_inv:.3f} > 0.5")
        if c >= 2.0:
            check(max_tv < 0.15, f"q={q},B={B} (c=2): max entry-marginal TV = {max_tv:.4f} < 0.15 "
                  "(ratio uniform before parts are, matrix case; Monte-Carlo noise ~0.01 at N=4000)")


# ---------------------------------------------------------------------------
# Part 3 — covering-radius / quantization kill gate at LLM group sizes
# ---------------------------------------------------------------------------

def nearest_e8_point(x):
    """Exact nearest E8 lattice point.  E8 = {z in Z^8 : sum z even}
    union {z in (Z+1/2)^8 : sum z even}.  Returns (point, squared distance)."""
    best = None
    bestd = None
    # coset 1: integers with even sum
    z = [round(v) for v in x]
    s = sum(z) % 2
    if s:
        # flip the coordinate with smallest |x_i - z_i| cost
        costs = [abs(x[i] - z[i]) for i in range(8)]
        # flipping z_i by +-1 changes sum parity; choose cheapest flip direction
        best_flip = None
        for i in range(8):
            for delta in (1, -1):
                c = abs(x[i] - (z[i] + delta)) - costs[i]
                if best_flip is None or c < best_flip[0]:
                    best_flip = (c, i, delta)
        _, i, delta = best_flip
        z[i] += delta
    d = sum((x[i] - z[i]) ** 2 for i in range(8))
    best, bestd = z, d
    # coset 2: half-integers with even sum
    h = [math.floor(v) + 0.5 for v in x]
    s = int(sum(2 * v for v in h)) % 4  # sum of half-integers*2 parity tracking
    # sum h_i = (sum of (2h_i))/2 ; need sum h_i even  <=>  sum(2h_i) ≡ 0 mod 4
    if s % 4 != 0:
        costs = [abs(x[i] - h[i]) for i in range(8)]
        best_flip = None
        for i in range(8):
            for delta in (1.0, -1.0):
                c = abs(x[i] - (h[i] + delta)) - costs[i]
                if best_flip is None or c < best_flip[0]:
                    best_flip = (c, i, delta)
        _, i, delta = best_flip
        h[i] += delta
    d2 = sum((x[i] - h[i]) ** 2 for i in range(8))
    if d2 < bestd:
        best, bestd = h, d2
    return best, bestd


def part3_covering_kill_gate():
    receipt("--- Part 3: covering-radius / quantization kill gate at d in {8,16,32,64,128} ---")
    dims = (8, 16, 32, 64, 128)

    # 3a. STRUCTURAL OBSTRUCTION (exact, provable): BDD gap gamma decodes only within
    # lambda_1/gamma of the lattice, but any covering/quantization operator must reach
    # the covering radius mu(L) >= lambda_1(L)/2.  gamma = 3 d^(3/4) > 2 for all d >= 1,
    # so lambda_1/gamma < lambda_1/2 <= mu: the note's BDD operator NEVER covers.
    receipt("3a. BDD-gap vs covering-radius obstruction (mu(L) >= lambda_1(L)/2):")
    for d in dims:
        gamma = 3.0 * d ** 0.75
        ratio = gamma / 2.0  # decoding radius is lambda_1/gamma; covering needs >= lambda_1/2
        receipt(f"  d={d}: gap gamma=3*d^0.75={gamma:.3f}; decoding radius=lambda1/{gamma:.2f}; "
                f"covering needs >= lambda1/2; shortfall factor gamma/2={ratio:.3f}")
        check(gamma > 2.0, f"d={d}: gamma={gamma:.3f} > 2 => BDD radius lambda1/gamma < lambda1/2 <= mu(L) "
              "(operator cannot cover at this d)")
    receipt("  => VERDICT 3a: STRUCTURAL obstruction at every d (not merely galactic): "
            "a gap->2 BDD operator never achieves covering/quantization coverage.")

    # 3b. Baseline quantization MSE (cubic Z^d exact; E8 at d=8 measured exactly).
    receipt("3b. baseline quantizer MSE (source uniform on [-1/2,1/2]^d, det-1 lattices):")
    mse_cubic = 1.0 / 12.0
    receipt(f"  cubic Z^d (any d): exact per-dim MSE = 1/12 = {mse_cubic:.6f}; "
            f"worst-case covering radius = sqrt(d)/2")
    for d in dims:
        receipt(f"  d={d}: cubic covering radius sqrt(d)/2 = {math.sqrt(d) / 2:.4f}")
    rng = random.Random(71)
    N = 20000
    tot = 0.0
    worst = 0.0
    for _ in range(N):
        x = [rng.uniform(-0.5, 0.5) for _ in range(8)]
        _, d2 = nearest_e8_point(x)
        tot += d2
        worst = max(worst, d2)
    mse_e8 = tot / N / 8.0
    receipt(f"  E8 (d=8, det=1): measured per-dim MSE = {mse_e8:.6f} over {N} uniform points "
            f"(cubic = {mse_cubic:.6f}); measured worst squared error = {worst:.4f} "
            f"(E8 covering radius^2 = 1.0 exactly, deep holes at distance 1)")
    check(mse_e8 < mse_cubic, f"E8 MSE {mse_e8:.6f} < cubic 1/12 {mse_cubic:.6f} (E8 baseline gain confirmed)")
    check(abs(worst - 1.0) < 0.05 or worst <= 1.0 + 1e-9,
          f"E8 worst squared error {worst:.4f} <= 1 (covering radius^2 = 1)")
    gain = mse_cubic / mse_e8
    receipt(f"  E8-vs-cubic MSE gain factor at d=8: {gain:.4f}x — this is the scale of gain a "
            "transferred operator must beat at realistic group sizes")

    # 3c. The note's proof operating point vs practice (exact arithmetic on the
    # constants in Statements.lean).
    receipt("3c. note-000071 proof operating point vs SiliQuant practice (4.5 bpw, E8 groups):")
    receipt("  d | q>=2^d (bits) | width>=sqrt(q)/0.99 (bits) | smoothe err 2^(-d/50) | "
            "ratio close 2^(-d/55) | key ~ d^3 bits")
    for d in dims:
        qbits = d
        wbits = d / 2.0 - math.log2(0.99)
        serr = 2.0 ** (-d / 50.0)
        rerr = 2.0 ** (-d / 55.0)
        keybits = d ** 3
        receipt(f"  d={d}: q>={qbits} bits | width>={wbits:.1f} bits | 2^(-d/50)={serr:.4f} | "
                f"2^(-d/55)={rerr:.4f} | key~{keybits} bits ({keybits / 8 / 1e6:.2f} MB)")
    # crossover where the proof's error bounds become meaningful
    n_star_001 = math.ceil(50 * math.log2(100))   # 2^(-n/50) <= 0.01
    n_star_1e3 = math.ceil(55 * math.log2(1000))  # 2^(-n/55) <= 0.001
    receipt(f"  crossover n* where smoothing error 2^(-n/50) <= 0.01: n* = {n_star_001} "
            f"(there width >= 2^{n_star_001 / 2:.0f}, key ~ {n_star_001 ** 3 / 8 / 1e6:.1f} MB)")
    receipt(f"  crossover n* where ratio closeness 2^(-n/55) <= 0.001: n* = {n_star_1e3}")
    check(n_star_001 > 128, f"proof-meaningful crossover n*={n_star_001} > 128 (all realistic group sizes)")
    # exponent crossovers (gap vs prior gaps) — tiny n, but proof vacuous there
    n_vs_regev = math.ceil(3.0 ** (4.0 / 3.0))     # 3 n^{3/4} < n^{3/2}
    n_vs_lwe = 82                                   # 3 n^{3/4} < n  <=>  n^{1/4} > 3
    receipt(f"  exponent crossovers: 3n^(3/4) < n^(3/2) (Regev classical) for n >= {n_vs_regev}; "
            f"3n^(3/4) < n (LWE) for n >= {n_vs_lwe} — but at those n the proof's error "
            f"2^(-n/55) >= {2.0 ** (-n_vs_lwe / 55.0):.3f} is vacuous")
    check(2.0 ** (-n_vs_lwe / 55.0) > 0.3,
          f"at the exponent crossover n={n_vs_lwe} the proof bound 2^(-n/55)={2.0 ** (-n_vs_lwe / 55.0):.3f} "
          "is still weak (>0.3), i.e. vacuous as a uniformity guarantee")
    receipt("  => VERDICT 3c: GALACTIC_OBSTRUCTION with exact crossover n* ~= "
            f"{n_star_001}..{n_star_1e3}; practice sits at d <= 128 with 4.5 bpw.")

    # 3d. Empirical ratio uniformity at the PRACTICAL operating point vs the proof's
    # (vacuous) bound there: phenomenon is finite-d real, proof is not.
    receipt("3d. ratio uniformity at practical parameters (q near 2^8, B near sqrt(q)) vs proof bound:")
    for q, B in ((251, 16), (251, 32), (65521, 256)):
        check(is_prime(q), f"q={q} prime")
        counts, total = ratio_distribution(q, B)
        tv = float(tv_from_uniform(counts, total, q))
        # proof bound at dimension n: Close(2^(-n/55)); scalar case n=1 => 2^(-1/55)
        proof_bound = 2.0 ** (-1.0 / 55.0)
        receipt(f"  q={q}, B={B} (B/sqrt(q)={B / math.sqrt(q):.2f}): measured exact TV={tv:.6f}; "
                f"note's proof bound at n=1 is Close(2^(-1/55))={proof_bound:.4f} (vacuous)")
        check(tv < proof_bound, f"q={q},B={B}: empirical TV {tv:.4f} far below the vacuous proof bound "
              f"{proof_bound:.4f} — phenomenon real at finite size, proof silent there")


# ---------------------------------------------------------------------------

def main():
    part1_scalar_ratio()
    part2_matrix_ratio()
    part3_covering_kill_gate()
    print("\n".join(RECEIPTS))
    print()
    if FAILURES:
        print(f"RESULT: {len(FAILURES)} CHECK(S) FAILED")
        for f in FAILURES:
            print("  " + f)
        sys.exit(1)
    print(f"RESULT: ALL {len([r for r in RECEIPTS if r.startswith('PASS')])} CHECKS PASSED "
          f"({len(RECEIPTS)} receipt lines)")
    sys.exit(0)


main()
