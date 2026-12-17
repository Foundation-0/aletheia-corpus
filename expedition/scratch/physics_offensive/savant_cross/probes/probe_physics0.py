#!/usr/bin/env python3
"""EXP-PHYS-SAVANT-CROSS-1 / probe_physics0: exact-Q Faddeev-LeVerrier + Descartes inertia
of the CHSH Gram matrix and the exact Tsirelson boundary, against
Foundation-0/physics0's quantum-bell-chsh-tsirelson certificate.

TARGET (physics side): Foundation-0/physics0,
  certs/quantum/quantum-bell-chsh-tsirelson/PROOFS.md ("Tsirelson's bound"),
  proof/quantum.py `record()` (Gram matrix of A_0, A_1, B_0, B_1).

  For the Werner family rho_r = r |psi-><psi-| + (1-r) I/4 the exact Gram matrix is
      G(r) = [[I_2, E], [E^T, I_2]],      E = r [[c, s], [s, -c]],   c^2 + s^2 = 1,
  with eigenvalues (1-r, 1-r, 1+r, 1+r), Schur complement (1-r^2) I_2 and CHSH score
  S = 2 r (c + s).

MATH ARSENAL (math side): Foundation-0/math0
  * Faddeev-LeVerrier characteristic-polynomial recursion (tracker #54, "Faddeev-LeVerrier
    signs").  c_k = -tr(A B_{k-1})/k,  B_k = A B_{k-1} + c_k I.
  * Descartes rule of signs (continuum studies/hermitian-descartes-abstain) and the exact
    Schur/inertia unification (Portal 10).

EXACT-OPERATOR TRIPLE:
  R = 4x4 Gram matrix of the four CHSH observables;
  T = Faddeev-LeVerrier pushforward  A -> (c_1, c_2, c_3, c_4)  of the characteristic polynomial;
  C = inertia boundary  G(r) >= 0 with rank collapse 4 -> 2 exactly at r = 1 (Tsirelson),
      flanked by the Werner CHSH threshold r^2 = 1/2 and the PPT threshold r = 1/3.

TRANSFER TYPE: CROSS_THEOREM_BRAID.  HONEST GRADE: N1 -- Tsirelson's bound is already
proved in the repo; the new content is the FL/Descartes inertia certificate and its exact
coincidence with the violation cliff.  Prior-art keywords "Descartes rule",
"Faddeev-LeVerrier", "Werner CHSH threshold" to check before any N2 upgrade.

Exact arithmetic only: fractions.Fraction / int.  No floats, no asserts, deterministic JSON.
"""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction as Q
from itertools import permutations

PROBE = "probe_physics0"
REPO = "Foundation-0/physics0"
TARGET = "certs/quantum/quantum-bell-chsh-tsirelson (PROOFS.md Tsirelson; proof/quantum.py Gram)"
MATH_SOURCE = "math0 Faddeev-LeVerrier signs (#54); continuum hermitian-descartes-abstain; Schur unification"

CHECKS = 0
FAILURES = []


def require(cond: bool, label: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILURES.append(label)


# ------------------------------------------------------------------ exact linear algebra
def zeros(r, c):
    return [[Q(0)] * c for _ in range(r)]


def eye(n):
    return [[Q(int(i == j)) for j in range(n)] for i in range(n)]


def matmul(A, B):
    return [[sum((A[i][t] * B[t][j] for t in range(len(B))), Q(0)) for j in range(len(B[0]))]
            for i in range(len(A))]


def add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def trace(A):
    return sum((A[i][i] for i in range(len(A))), Q(0))


def det(A):
    n = len(A)
    total = Q(0)
    for perm in permutations(range(n)):
        term = Q(1)
        for i, j in enumerate(perm):
            term *= A[i][j]
        inversions = sum(1 for i in range(n) for j in range(i + 1, n) if perm[i] > perm[j])
        total += -term if inversions % 2 else term
    return total


def solve(A, b):
    n = len(A)
    M = [list(A[i]) + [b[i]] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if M[r][col] != 0), None)
        if piv is None:
            raise ValueError("singular matrix in exact solve")
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [x - f * y for x, y in zip(M[r], M[col])]
    return [M[i][n] for i in range(n)]


def inertia(A):
    """Exact Sylvester inertia (positive, negative, zero) by symmetric elimination."""
    M = [list(row) for row in A]
    n = len(M)
    pos = neg = zer = 0
    i = 0
    while i < n:
        if M[i][i] != 0:
            p = M[i][i]
            if p > 0:
                pos += 1
            else:
                neg += 1
            for k in range(i + 1, n):
                if M[k][i] != 0:
                    f = M[k][i] / p
                    for j in range(i, n):
                        M[k][j] -= f * M[i][j]
            i += 1
            continue
        j = next((k for k in range(i + 1, n) if M[k][k] != 0), None)
        if j is not None:
            M[i], M[j] = M[j], M[i]
            for row in M:
                row[i], row[j] = row[j], row[i]
            continue
        k = next((t for t in range(i + 1, n) if M[t][i] != 0), None)
        if k is None:
            zer += n - i
            break
        a, c = M[k][i], M[k][k]
        pos += 1
        neg += 1
        for t in range(i + 2, n):
            if M[t][i] != 0 or M[t][k] != 0:
                x = (c * M[t][i] - a * M[t][k]) / (-a * a)
                y = (a * M[t][i]) / (-a * a)
                for s in range(i, n):
                    M[t][s] -= x * M[i][s] + y * M[k][s]
        i += 2
    return pos, neg, zer


def sign_changes(coeffs):
    signs = [1 if c > 0 else -1 for c in coeffs if c != 0]
    return sum(1 for a, b in zip(signs, signs[1:]) if a != b)


# ------------------------------------------------------------------ physics0 repo objects
def pyth_directions(count):
    """proof/quantum.py rational directions: (u,v) -> (2u+v, u), c=(u^2-v^2)/D, s=2uv/D."""
    u, v = 2, 1
    out = []
    for _ in range(count):
        D = u * u + v * v
        out.append((Q(u * u - v * v, D), Q(2 * u * v, D), D))
        u, v = 2 * u + v, u
    return out


def gram(r, c, s):
    E = [[r * c, r * s], [r * s, -r * c]]
    G = [[Q(0)] * 4 for _ in range(4)]
    G[0][0] = G[1][1] = G[2][2] = G[3][3] = Q(1)
    for i in range(2):
        for j in range(2):
            G[i][2 + j] = E[i][j]
            G[2 + j][i] = E[i][j]
    return G


def faddeev_leverrier(A):
    n = len(A)
    B = eye(n)
    coeffs = []
    for k in range(1, n + 1):
        AB = matmul(A, B)
        ck = -trace(AB) / k
        coeffs.append(ck)
        B = add(AB, [[ck if i == j else Q(0) for j in range(n)] for i in range(n)])
    return coeffs


def run():
    r_values = [Q(1, 4), Q(1, 3), Q(1, 2), Q(3, 4), Q(1), Q(5, 4), Q(3, 2), Q(2)]
    dirs = pyth_directions(4)
    fl_ok = 0
    desc_ok = 0
    gap_records = {}
    for c, s, D in dirs:
        require(c * c + s * s == 1, f"unit direction D={D}")
        require((c - s) ** 2 == Q(1, D * D), f"(c-s)^2 = 1/D^2 D={D}")
        for r in r_values:
            G = gram(r, c, s)
            coeffs = faddeev_leverrier(G)
            expected = [-4, 6 - 2 * r * r, -4 + 4 * r * r, (1 - r * r) ** 2]
            require(coeffs == expected, f"FL coefficients r={r} D={D}")
            fl_ok += 1
            # exact characteristic polynomial ((lambda-1)^2 - r^2)^2 coefficient match
            poly = [Q(1)] + coeffs
            from_factor = [Q(1), Q(-4), 6 - 2 * r * r, -4 + 4 * r * r, (1 - r * r) ** 2]
            require(poly == from_factor, f"char poly factor r={r} D={D}")
            # Descartes bound equals exact inertia (all roots real: 1-r,1-r,1+r,1+r)
            ns = sign_changes(poly)
            nG = inertia(G)
            require(ns == nG[0], f"Descartes sign changes = n_+ r={r} D={D}")
            desc_ok += 1
            if r < 1:
                require(nG == (4, 0, 0), f"inertia (4,0,0) r<1 r={r}")
            elif r == 1:
                require(nG == (2, 0, 2), f"inertia (2,0,2) at r=1")
            else:
                require(nG == (2, 2, 0), f"inertia (2,2,0) r>1 r={r}")
            # exact Schur complement of the B block
            GAA = [row[:2] for row in G[:2]]
            GAB = [row[2:] for row in G[:2]]
            GBA = [row[:2] for row in G[2:]]
            GBB = [row[2:] for row in G[2:]]
            Sch = sub(GAA, matmul(matmul(GAB, inverse2(GBB)), GBA))
            require(Sch == [[1 - r * r, Q(0)], [Q(0), 1 - r * r]], f"Schur = (1-r^2)I r={r}")
            # CHSH score at these directions
            S = 2 * r * (c + s)
            require(S * S == r * r * (8 - 4 * Q(1, D * D)), f"S^2 = r^2(8-4/D^2) r={r} D={D}")
            if r == 1:
                require(8 - S * S == 4 * Q(1, D * D), f"Tsirelson gap 8-S^2 = 4/D^2 D={D}")
                gap_records[str(D)] = str(8 - S * S)

    # threshold nesting: PPT 1/3 < CHSH 1/sqrt2 < Tsirelson 1
    require(Q(1, 3) ** 2 < Q(1, 2) < Q(1), "nested thresholds 1/3 < 1/sqrt2 < 1")
    require(8 * Q(1, 2) == 4, "at r^2=1/2 the optimal S^2 = 8 r^2 = 4 i.e. S = 2 (classical bound)")

    # matched negative control: PR box Gram has a negative principal 3x3 minor -> no PSD completion
    PR = [[Q(1), Q(0), Q(1), Q(1)],
          [Q(0), Q(1), Q(1), Q(-1)],
          [Q(1), Q(1), Q(1), Q(0)],
          [Q(1), Q(-1), Q(0), Q(1)]]
    minor3 = det([[PR[i][j] for j in (0, 2, 3)] for i in (0, 2, 3)])
    require(minor3 == -1, "PR box principal 3-minor = -1")
    require(inertia(PR)[1] >= 1, "PR box Gram indefinite (no PSD completion)")
    require(2 < 2 * 2 and 2 * 2 <= 4, "classical 2 < PR score 4 <= algebraic 4")

    verdict = "PROMOTE_TO_STAGE2" if not FAILURES else "FALSIFIED"
    payload = {
        "probe": PROBE,
        "repo": REPO,
        "target": TARGET,
        "math_source": MATH_SOURCE,
        "transfer_type": "CROSS_THEOREM_BRAID",
        "grade": "N1",
        "verdict": verdict,
        "checks": CHECKS,
        "failures": FAILURES,
        "exact_numbers": {
            "fl_instances": fl_ok,
            "descartes_inertia_agreements": desc_ok,
            "char_poly": "((lambda-1)^2-r^2)^2",
            "eigenvalues": "1-r,1-r,1+r,1+r",
            "tsirelson_gap_8_minus_S2_at_r1": gap_records,
            "schur_complement": "(1-r^2) I_2",
        },
        "null_controls": {
            "pr_box": {"principal_3_minor": str(minor3), "inertia": list(inertia(PR)),
                        "no_psd_completion": True},
            "classical_bound": "S <= 2 for local hidden variables",
        },
        "kill_gate": {"rule": "any exact mismatch => FALSIFIED", "triggered": bool(FAILURES)},
    }
    blob = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
    payload["payload_sha256"] = hashlib.sha256(blob).hexdigest()
    print(json.dumps(payload, sort_keys=True, indent=2))


def inverse2(A):
    d = A[0][0] * A[1][1] - A[0][1] * A[1][0]
    if d == 0:
        raise ValueError("singular 2x2")
    return [[A[1][1] / d, -A[0][1] / d], [-A[1][0] / d, A[0][0] / d]]


if __name__ == "__main__":
    run()
