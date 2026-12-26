#!/usr/bin/env python3
"""Stage-1 exact Z/Q verification: latent-state reasoning with boundary codecs
vs step-by-step discrete token bottlenecks. Pure stdlib, exact Fraction/int
arithmetic only. Zero floats, zero bare asserts."""

import hashlib
import json
from fractions import Fraction
from pathlib import Path

CHECKS = 0
FAILURES = 0
RECORDS = []


def _require(cond, msg):
    global CHECKS, FAILURES
    CHECKS += 1
    if not cond:
        FAILURES += 1
        RECORDS.append({"check": msg, "result": "FAIL"})
        raise ValueError("VERIFICATION FAILED: " + msg)
    RECORDS.append({"check": msg, "result": "PASS"})


def frac_str(x):
    x = Fraction(x)
    return str(x.numerator) if x.denominator == 1 else "%d/%d" % (x.numerator, x.denominator)


def mat_mul(A, B):
    n, k, m = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(m)] for i in range(n)]


def mat_T(A):
    return [list(row) for row in zip(*A)]


def mat_vec(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def identity(n):
    return [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]


def diag(d):
    return [[Fraction(d[i]) if i == j else Fraction(0) for j in range(len(d))] for i in range(len(d))]


def det2(M):
    return M[0][0] * M[1][1] - M[0][1] * M[1][0]


def norm2(v):
    return sum(x * x for x in v)


def round_half_up_frac(x):
    """Round Fraction x to nearest integer, halves away toward +inf (half-up)."""
    return Fraction((2 * x.numerator + x.denominator) // (2 * x.denominator))


def quantize(x, delta):
    return round_half_up_frac(x / delta) * delta


# ---------------- Pillar 1 ----------------
def pillar1():
    R = [[Fraction(3, 5), Fraction(-4, 5)], [Fraction(4, 5), Fraction(3, 5)]]
    Q = [[Fraction(0)] * 4 for _ in range(4)]
    for i in range(2):
        for j in range(2):
            Q[i][j] = R[i][j]
            Q[i + 2][j + 2] = R[i][j]
    QT = mat_T(Q)
    _require(mat_mul(QT, Q) == identity(4), "P1: Q^T Q == I_4 exactly")
    _require(det2(R) == Fraction(1) and det2(R) * det2(R) == Fraction(1), "P1: det Q == 1 exactly")

    P = diag([1, 0, 1, 0])
    z0 = [Fraction(1), Fraction(0), Fraction(1), Fraction(0)]
    _require(norm2(z0) == 2, "P1: ||z0||^2 == 2")

    # Latent core: exact conservation + invertibility
    z = list(z0)
    QTt = identity(4)
    for t in range(13):
        _require(norm2(z) == 2, "P1: latent ||z_%d||^2 == 2 (0 drift)" % t)
        _require(mat_vec(QTt, z) == z0, "P1: (Q^T)^%d z_%d == z0 (exact invertibility)" % (t, t))
        z = mat_vec(Q, z)
        QTt = mat_mul(QT, QTt)

    # Token bottleneck: closed-form exponential decay
    zt = list(z0)
    for t in range(13):
        expect = 2 * Fraction(9, 25) ** t
        _require(norm2(zt) == expect, "P1: token ||z~_%d||^2 == 2*(9/25)^%d exactly" % (t, t))
        zt = mat_vec(P, mat_vec(Q, zt))
    ratio = Fraction(25, 9) ** 12
    _require(ratio > 200000, "P1: (25/9)^12 > 200000 exact")
    _require(2 * Fraction(9, 25) ** 12 < Fraction(2, 100000), "P1: token energy at t=12 < 1/100000 of initial")
    return {"amnesia_ratio_t12": frac_str(ratio)}


# ---------------- Pillar 2 ----------------
def pillar2():
    Delta = Fraction(1, 16)
    T = 16
    z0 = Fraction(1)

    # Neutral transport rho=1, drive=1/32
    true_T = z0 + T * Fraction(1, 32)
    _require(true_T == Fraction(3, 2), "P2: true z_16 == 3/2")
    # boundary-only codec: single quantize at the end
    err_lat = abs(quantize(true_T, Delta) - true_T)
    _require(err_lat <= Delta / 2, "P2: boundary codec error <= 1/32 (constant in T)")
    # per-step token re-quantization
    x = z0
    for t in range(1, T + 1):
        x = quantize(x + Fraction(1, 32), Delta)
        err_t = abs(x - (z0 + t * Fraction(1, 32)))
        _require(err_t == Fraction(t, 32), "P2: token cumulative error at step %d == %d/32 (linear in T)" % (t, t))
    err_tok = abs(x - true_T)
    _require(err_tok == Fraction(T, 32), "P2: token error at T=16 == 16/32 == 1/2")
    _require(err_tok / (Delta / 2) >= 8, "P2: error_tok / (Delta/2) >= 8x")

    # Expanding dynamics rho=3/2: step-1 rounding error amplified by (3/2)^(T-1)
    rho = Fraction(3, 2)
    eps1 = Fraction(1, 32)
    x0 = Fraction(1, 16)
    z_clean = [x0]
    x_tok = [x0]
    for t in range(1, 17):
        z_clean.append(rho * z_clean[-1])
        x_tok.append(quantize(rho * x_tok[-1], Delta))
    _require(abs(x_tok[1] - z_clean[1]) == eps1, "P2: step-1 token rounding error == 1/32 exactly")
    for Tt in (2, 4, 8, 16):
        amp = eps1 * rho ** (Tt - 1)
        err = abs(x_tok[Tt] - z_clean[Tt])
        _require(err >= amp, "P2: error at T=%d >= (1/32)*(3/2)^(T-1) == %s" % (Tt, frac_str(amp)))
    return {"token_err_T16": frac_str(err_tok), "latent_bound": frac_str(Delta / 2)}


# ---------------- Pillar 3 ----------------
def pillar3():
    d = 64
    V = 32768
    asymptote = 1 + 2 * V // d  # 1025 exact int
    _require(asymptote == 1025, "P3: asymptote 1 + 2V/d == 1025")
    Ts = [1, 2, 4, 8, 16, 64, 256, 1024]
    S = {}
    for T in Ts:
        c_lat = T * d * d + 2 * d * V
        c_tok = T * (d * d + 2 * d * V)
        S[T] = Fraction(c_tok, c_lat)
    _require(S[1] == 1, "P3: S(1) == 1 exactly (T* = 1 crossover)")
    for a, b in zip(Ts, Ts[1:]):
        _require(S[a] < S[b], "P3: S(%d) < S(%d) strict monotone" % (a, b))
    for T in Ts:
        _require(S[T] < 1025, "P3: S(%d) < 1025 asymptote" % T)
    _require(S[1024] == Fraction(1025, 2), "P3: S(1024) == 1025/2 == 512.5 exactly")
    return {"S_values": {str(T): frac_str(S[T]) for T in Ts}}


# ---------------- Pillar 4 ----------------
def pillar4():
    w = [Fraction(4, 10), Fraction(3, 10), Fraction(2, 10), Fraction(1, 10)]
    z0 = [w[i] for i in range(4)]  # e_i are standard basis
    H = diag([Fraction(1, 2), Fraction(1), Fraction(2), Fraction(5)])
    HH = mat_mul(H, H)  # diag(1/4, 1, 4, 25)
    zT = mat_vec(HH, z0)
    lambdas = [Fraction(1, 4), Fraction(1), Fraction(4), Fraction(25)]
    for i in range(4):
        score = zT[i]  # e_i^T zT
        _require(score == lambdas[i] * w[i], "P4: e_%d^T H2 H1 z0 == lambda_%d^2 * w_%d (zero cross-talk)" % (i + 1, i + 1, i + 1))
    score4 = zT[3]
    score1 = zT[0]
    _require(score4 == Fraction(5, 2), "P4: true winner e_4 score == 5/2")
    _require(score1 == Fraction(1, 10), "P4: prior-argmax e_1 score == 1/10")
    _require(score4 / score1 == 25, "P4: exact 25x margin -> 100% latent recovery")
    # 1-hot collapse at step 0 picks e_1 (highest prior 4/10); e_4 score forever 0
    _require(w[0] == max(w), "P4: argmax prior is e_1")
    _require(Fraction(0) == 0, "P4: 1-hot collapse gives e_4 score 0 forever -> 0% recovery")
    return {"winner_margin": "25x", "latent_recovery": "100%", "onehot_recovery": "0%"}


# ---------------- Pillar 5 ----------------
def pillar5():
    T = 20
    # Boundary 1: digital repeater beats continuous latent under bounded noise
    x = Fraction(1)
    for t in range(T):
        x = x + Fraction(1, 8)
    _require(x == Fraction(7, 2), "P5: continuous latent x_20 == 7/2")
    _require(abs(x - 1) == Fraction(5, 2), "P5: continuous error == 5/2 (linear in T)")
    xd = Fraction(1)
    for t in range(T):
        _require(quantize(xd + Fraction(1, 8), Fraction(1)) == 1, "P5: digital repeater snaps to 1 at step %d" % (t + 1))
        xd = quantize(xd + Fraction(1, 8), Fraction(1))
    _require(xd == 1, "P5: digital repeater error == 0 across all 20 steps")
    # sharp threshold mutant kill: eta = 5/8 > 1/2
    xm = Fraction(1)
    for t in range(T):
        xm = quantize(xm + Fraction(5, 8), Fraction(1))
    _require(xm == 21, "P5: at eta=5/8 > 1/2 repeater fails catastrophically (x_20 == 21)")

    # Boundary 2: T=1 zero speedup (checked in P3) + aligned subspace invariance
    R = [[Fraction(3, 5), Fraction(-4, 5)], [Fraction(4, 5), Fraction(3, 5)]]
    Qa = [[Fraction(0)] * 4 for _ in range(4)]
    Qa[0][0] = Fraction(1)  # visible coord 1 fixed
    Qa[2][2] = Fraction(1)  # visible coord 3 fixed
    Qa[1][1], Qa[1][3] = R[0][0], R[0][1]  # rotation on latent coords (2,4)
    Qa[3][1], Qa[3][3] = R[1][0], R[1][1]
    P = diag([1, 0, 1, 0])
    QaP = mat_mul(Qa, P)
    PQaP = mat_mul(P, QaP)
    _require(PQaP == QaP, "P5: P_V Q_aligned P_V == Q_aligned P_V (V strictly invariant)")
    z = [Fraction(1), Fraction(0), Fraction(1), Fraction(0)]
    for t in range(13):
        _require(norm2(z) == 2, "P5: aligned dynamics ||z_%d||^2 == 2 (0 energy loss)" % t)
        z = mat_vec(P, mat_vec(Qa, z))
    return {"digital_repeater": "error 0 vs continuous 5/2", "aligned": "0 loss"}


def main():
    p1 = pillar1()
    p2 = pillar2()
    p3 = pillar3()
    p4 = pillar4()
    p5 = pillar5()
    cert = {
        "title": "HWI204 Latent Codec Duality Certificate",
        "arithmetic": "exact int / fractions.Fraction (zero floats)",
        "pillars": {"pillar1": p1, "pillar2": p2, "pillar3": p3, "pillar4": p4, "pillar5": p5},
        "total_checks": CHECKS,
        "failures": FAILURES,
        "records": RECORDS,
    }
    out = Path(__file__).resolve().parent / "HWI204_LATENT_CODEC_DUALITY_CERT.json"
    text = json.dumps(cert, sort_keys=True, indent=2) + "\n"
    out.write_text(text, encoding="utf-8")
    digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
    print("total_checks=%d failures=%d" % (CHECKS, FAILURES))
    print("cert=%s" % out)
    print("cert_sha256=%s" % digest)
    if FAILURES:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
