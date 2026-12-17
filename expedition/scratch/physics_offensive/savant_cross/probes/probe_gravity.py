#!/usr/bin/env python3
"""EXP-PHYS-SAVANT-CROSS-1 / probe_gravity: exact-Q inertia + Schur-complement + rank-envelope
certificate for the AeST scalar Hessian in Foundation-0/gravity.

TARGET (physics side): Foundation-0/gravity,
  research/robust-spectral-stability-202612/THEORY.md, "AeST scalar sector" (EXACT-Q),
  and research/robust-spectral-stability-202612/verify.py `hessian()` energy polarization.

  Reduced Hessian in (chi, p, P):
      H = [[2rbd/B,   -b/B,      -b/B],
           [-b/B,     1/8 + v,   v    ],
           [-b/B,     v,         v - 1/(4r)]],   v = 1/(2Br), b = 2-B, d = 2+B*lambda
  Leading minors and fast mode:
      Delta_1 = 2rbd/B
      Delta_2 = bT/(4B),        T = rd + 4(1+lambda)
      Delta_3 = bS/(16Br),      S = br*lambda - 4(1+lambda)
      c_s^2   = bd/(4B)
      S_P     = Delta_3/Delta_2 = S/(4rT)          (scalar Schur complement)

MATH ARSENAL (math side):
  * Foundation-0/expedition audit AUDIT-002 / frontier Portal 1: projected novel-subspace rank
    envelope R_opt(u,t,S,b) (spectral-inertia, N2). Its b = 0 corollary is the exact
    Rényi-2 effective-rank inequality n_+(M) >= (tr M)^2 / tr(M^2) for M self-adjoint, tr M > 0.
  * Foundation-0/expedition audit AUDIT-011 / Portal 10: exact fiber-elimination = Schur
    complement unification (gravity row, N2): Sylvester inertia additivity
    n(H) = n(H_ff) + n(S_P) for H_ff nonsingular.

TRANSFER TYPE: CROSS_THEOREM_BRAID (two verified math-arsenal N2 operators onto a live gravity
EXACT-Q wall).  HONEST GRADE: N1 -- the Schur identity is already stated in the repo; the new
content is the exact inertia trichotomy certificate, the rank-envelope lower bound and the
principal-subblock counterexample.  Prior-art keywords to check before any N2 upgrade:
"Sylvester law of inertia", "Schur complement", "effective rank", "AeST Hamiltonian reduction".

Exact arithmetic only: fractions.Fraction / int.  No floats, no asserts, deterministic JSON.
"""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction as Q
from itertools import permutations

PROBE = "probe_gravity"
REPO = "Foundation-0/gravity"
TARGET = "research/robust-spectral-stability-202612/THEORY.md AeST scalar sector (r, B, lambda)"
MATH_SOURCE = ("AUDIT-002 R_opt rank envelope (N2); AUDIT-011 exact Schur/inertia unification (N2)")

CHECKS = 0
FAILURES = []


def require(cond: bool, label: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILURES.append(label)


# ------------------------------------------------------------------ exact linear algebra
def mat(rows):
    return [[Q(x) for x in row] for row in rows]


def det(A):
    n = len(A)
    if n == 0:
        return Q(1)
    total = Q(0)
    for perm in permutations(range(n)):
        term = Q(1)
        for i, j in enumerate(perm):
            term *= A[i][j]
            if term == 0:
                break
        if term != 0:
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
    """Exact Sylvester inertia of a symmetric rational matrix by symmetric elimination."""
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


# ------------------------------------------------------------------ gravity repo equations
def energy(chi, p, charge, r, B, lam):
    """Verbatim Legendre-transformed energy from gravity verify.py `hessian()` (EXACT-Q)."""
    b = 2 - B
    gamma = p / 8
    phi = charge / (4 * r)
    field = ((p + charge) / (2 * r) - b * chi) / B
    lagrangian = 4 * gamma * gamma + r * (-2 * phi * phi + B * field * field
                                        + 2 * b * field * chi - b * (1 + lam) * chi * chi)
    return p * (gamma + phi) + (p + charge) * (field - phi) - lagrangian


def hessian_from_energy(r, B, lam):
    """Polarized Hessian in the canonical basis (chi, p, P) -- gravity verify.py construction."""
    units = [tuple(Q(int(i == j)) for i in range(3)) for j in range(3)]
    values = [energy(*e, r, B, lam) for e in units]
    H = [[Q(0)] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(i, 3):
            e = tuple(units[i][t] + units[j][t] for t in range(3))
            val = energy(*e, r, B, lam) - values[i] - values[j]
            H[i][j] = val
            H[j][i] = val
    return H


def hessian_closed(r, B, lam):
    """THEORY.md closed form."""
    b = 2 - B
    d = 2 + B * lam
    v = Q(1, 2) / (B * r)
    return mat([[2 * r * b * d / B, -b / B, -b / B],
                [-b / B, Q(1, 8) + v, v],
                [-b / B, v, v - Q(1, 4) / r]])


def trace(A):
    return sum((A[i][i] for i in range(len(A))), Q(0))


def frob2(A):
    return sum((A[i][j] * A[i][j] for i in range(len(A)) for j in range(len(A))), Q(0))


# ------------------------------------------------------------------ probe body
def run():
    grid_r = [Q(1, 2), Q(1), Q(2), Q(5), Q(7), Q(8), Q(9), Q(16)]
    grid_B = [Q(1, 2), Q(1), Q(3, 2)]
    grid_l = [Q(-1, 2), Q(0), Q(1), Q(2)]

    inertia_counts = {"3,0,0": 0, "2,1,0": 0, "2,0,1": 0}
    rank_slack_min = None
    subblock_witness = None
    boundary = None
    for r in grid_r:
        for B in grid_B:
            for lam in grid_l:
                b = 2 - B
                d = 2 + B * lam
                T = r * d + 4 * (1 + lam)
                S = b * r * lam - 4 * (1 + lam)
                tag = f"r={r},B={B},lam={lam}"

                H = hessian_from_energy(r, B, lam)
                Hc = hessian_closed(r, B, lam)
                require(H == Hc, f"energy polarization vs closed H [{tag}]")

                D1 = H[0][0]
                D2 = det([row[:2] for row in H[:2]])
                D3 = det(H)
                require(D1 == 2 * r * b * d / B, f"Delta_1 closed form [{tag}]")
                require(D2 == b * T / (4 * B), f"Delta_2 closed form [{tag}]")
                require(D3 == b * S / (16 * B * r), f"Delta_3 closed form [{tag}]")

                Hff = [row[:2] for row in H[:2]]
                hfP = [H[0][2], H[1][2]]
                SP = H[2][2] - sum((hfP[i] * solve(Hff, hfP)[i] for i in range(2)), Q(0))
                require(SP == D3 / D2, f"Schur complement = Delta_3/Delta_2 [{tag}]")
                require(SP == S / (4 * r * T), f"Schur complement = S/(4rT) [{tag}]")

                nH = inertia(H)
                require(nH[0] + nH[1] + nH[2] == 3, f"inertia sum [{tag}]")
                # nH is (positive, negative, zero)
                if S > 0:
                    require(nH == (3, 0, 0), f"inertia (3,0,0) iff S>0 [{tag}]")
                    inertia_counts["3,0,0"] += 1
                elif S == 0:
                    require(nH == (2, 0, 1), f"inertia (2,0,1) at S=0 [{tag}]")
                    inertia_counts["2,0,1"] += 1
                else:
                    require(nH == (2, 1, 0), f"inertia (2,1,0) iff S<0 [{tag}]")
                    inertia_counts["2,1,0"] += 1

                nff = inertia(Hff)
                nsp = inertia([[SP]])
                require((nH[0], nH[1], nH[2]) ==
                        (nff[0] + nsp[0], nff[1] + nsp[1], nff[2] + nsp[2]),
                        f"Sylvester inertia additivity under Schur elimination [{tag}]")

                trH, trH2 = trace(H), frob2(H)
                if trH > 0:
                    bound = trH * trH / trH2
                    require(Q(nH[0]) >= bound, f"effective-rank envelope n_+ >= (trH)^2/trH^2 [{tag}]")
                    slack = Q(nH[0]) - bound
                    if rank_slack_min is None or slack < rank_slack_min:
                        rank_slack_min = slack

                # matched principal-subblock control: (p,P) block indefinite while c_s^2 > 0
                Hpp = [row[1:] for row in H[1:]]
                detPP = det(Hpp)
                require(detPP == (b * r - 4) / (32 * B * r * r), f"(p,P) block determinant [{tag}]")
                cs2 = b * d / (4 * B)
                if detPP < 0 and cs2 > 0 and subblock_witness is None:
                    subblock_witness = {"tag": tag, "det_pp": str(detPP), "c_s2": str(cs2),
                                        "inertia_pp": list(inertia(Hpp)), "inertia_full": list(nH)}
                    require(inertia(Hpp)[0] >= 1 and inertia(Hpp)[1] >= 1,
                            f"indefinite (p,P) subblock has both signs [{tag}]")

    # exact boundary cliff at B = 1, lambda = 1: S = 0 at r = 8
    B, lam = Q(1), Q(1)
    for eps in [Q(1, 100), Q(1, 10)]:
        below, at, above = hessian_closed(8 - eps, B, lam), hessian_closed(8, B, lam), hessian_closed(8 + eps, B, lam)
        require(inertia(below) == (2, 1, 0), f"binding below cliff eps={eps}")
        require(inertia(at) == (2, 0, 1), f"marginal at cliff eps={eps}")
        require(inertia(above) == (3, 0, 0), f"stable above cliff eps={eps}")
        require(det(at) == 0 and det(below) < 0 < det(above), f"Delta_3 sign flip at cliff eps={eps}")
    boundary = {"B": "1", "lambda": "1", "r_binding": "8",
                "S_at_boundary": str(Q(1) * Q(8) * Q(1) - 4 * (1 + Q(1))),
                "inertia_pos_neg_zero_below": [2, 1, 0], "inertia_pos_neg_zero_at": [2, 0, 1], "inertia_pos_neg_zero_above": [3, 0, 0]}

    # domain edge B -> 2 (b -> 0): every leading minor collapses exactly
    Hd = hessian_closed(Q(3), Q(2), Q(1))
    require(Hd[0][0] == 0 and det([row[:2] for row in Hd[:2]]) == 0 and det(Hd) == 0,
            "B=2 domain edge collapses every leading minor")
    null_domain = {"B": "2", "reason": "b=0 => Delta_1=Delta_2=Delta_3=0 (degenerate, classification vacuous)"}

    # matched negative control: flip the sign of the b*field*chi cross term in the energy
    def energy_flipped(chi, p, charge, r, B, lam):
        b = 2 - B
        gamma, phi = p / 8, charge / (4 * r)
        field = ((p + charge) / (2 * r) - b * chi) / B
        lagrangian = 4 * gamma * gamma + r * (-2 * phi * phi + B * field * field
                                            - 2 * b * field * chi - b * (1 + lam) * chi * chi)
        return p * (gamma + phi) + (p + charge) * (field - phi) - lagrangian

    r0, B0, l0 = Q(7), Q(1), Q(1)
    units = [tuple(Q(int(i == j)) for i in range(3)) for j in range(3)]
    vals = [energy_flipped(*e, r0, B0, l0) for e in units]
    Hf = [[Q(0)] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(i, 3):
            e = tuple(units[i][t] + units[j][t] for t in range(3))
            Hf[i][j] = Hf[j][i] = energy_flipped(*e, r0, B0, l0) - vals[i] - vals[j]
    require(Hf != hessian_closed(r0, B0, l0), "flipped cross-term control differs from H")
    require(det(Hf) != det(hessian_closed(r0, B0, l0)), "flipped control changes Delta_3")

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
            "inertia_pos_neg_zero_instances": inertia_counts,
            "effective_rank_min_slack": str(rank_slack_min),
            "boundary_cliff": boundary,
            "principal_subblock_witness": subblock_witness,
        },
        "null_controls": {
            "domain_edge_B2": null_domain,
            "flipped_cross_term": {"H_differs": True,
                                   "det_full": str(det(hessian_closed(r0, B0, l0))),
                                   "det_flipped": str(det(Hf))},
        },
        "kill_gate": {"rule": "any exact mismatch => FALSIFIED", "triggered": bool(FAILURES)},
    }
    blob = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
    payload["payload_sha256"] = hashlib.sha256(blob).hexdigest()
    print(json.dumps(payload, sort_keys=True, indent=2))


if __name__ == "__main__":
    run()
