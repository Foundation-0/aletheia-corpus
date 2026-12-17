#!/usr/bin/env python3
"""EXP-PHYS-SAVANT-CROSS-1 / probe_continuum: exact-Q effective-resistance gain envelope on
Foundation-0/continuum's Thomson-Schur resistance Gram study.

TARGET (physics side): Foundation-0/continuum,
  studies/thomson-schur-resistance-gram/verify.py:
    * `energy_and_reduction` -- Thomson-Dirichlet energy identity E(i+d)=E(i)+E(d) and the
      Kron/Schur two-terminal identity  Lambda = [[1/R, -1/R], [-1/R, 1/R]];
    * `foster_and_updates`    -- Foster's first theorem  sum_e c_e R_e = n-1  and the
      Sherman-Morrison Rayleigh update  R_new = R0 - dc (v_u-v_w)^2/(1 + dc R_uw).

MATH ARSENAL (math side): Foundation-0/math0
  * packages/graph-rayleigh-lean -- series-parallel resistance, monotonicity, strict descent;
    "three observations determine the attainable gain interval at one positive rational
    contrast; four vertices suffice up to common scaling; three sometimes fail" (tracker #54).
  * packages/schur-cayley -- 31 axiom-free theorems on exact elimination / rational certificates.

EXACT-OPERATOR TRIPLE:
  R = weighted graph Laplacian L on a connected rational resistor network;
  T = Sherman-Morrison rank-one pushforward  L -> L + dc b b^T   (b = e_u - e_w);
  C = gain envelope  g(dc) = g_max * tau/(1+tau),  tau = dc*R_uw,
      g_max = d^2/(R0*R_uw) in [0,1], with g_max = 1 iff shorting the edge kills all s-t
      resistance.  For a 3-vertex triangle and the terminal edge this extremal value 1 is
      forced; on 4 vertices interior values 0 < g_max < 1 are attained (the "three sometimes
      fail / four suffice" separation, tested in the exact form proved here).

TRANSFER TYPE: CROSS_THEOREM_BRAID.  HONEST GRADE: N0 -- Sherman-Morrison and Rayleigh
monotonicity are classical; prior-art keywords "Rayleigh monotonicity", "Sherman-Morrison
resistance update", "Foster theorem" must be checked at the graph-rayleigh source before any
N1 upgrade.

Exact arithmetic only: fractions.Fraction / int.  No floats, no asserts, deterministic JSON.
"""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction as Q

PROBE = "probe_continuum"
REPO = "Foundation-0/continuum"
TARGET = "studies/thomson-schur-resistance-gram/verify.py energy_and_reduction + foster_and_updates"
MATH_SOURCE = "math0 packages/graph-rayleigh-lean (attainable gain interval) + schur-cayley (N2 exact elimination)"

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


def matmul(A, B):
    return [[sum((A[i][t] * B[t][j] for t in range(len(B))), Q(0)) for j in range(len(B[0]))]
            for i in range(len(A))]


def sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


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


def inverse(A):
    n = len(A)
    cols = []
    for i in range(n):
        e = [Q(0)] * n
        e[i] = Q(1)
        cols.append(solve(A, e))
    return [[cols[j][i] for j in range(n)] for i in range(n)]


# ------------------------------------------------------------------ continuum repo objects
def laplacian(n, edges):
    L = zeros(n, n)
    for (u, w), c in edges:
        L[u][u] += c
        L[w][w] += c
        L[u][w] -= c
        L[w][u] -= c
    return L


def harmonic_potential(n, edges, s, t):
    L = laplacian(n, edges)
    keep = [i for i in range(n) if i != t]
    Lr = [[L[i][j] for j in keep] for i in keep]
    rhs = [Q(1) if i == s else Q(0) for i in keep]
    vr = solve(Lr, rhs)
    v = [Q(0)] * n
    for idx, i in enumerate(keep):
        v[i] = vr[idx]
    return v, L


def r_eff(n, edges, s, t):
    v, _ = harmonic_potential(n, edges, s, t)
    return v[s] - v[t]


def quad(A, x):
    return sum((x[i] * A[i][j] * x[j] for i in range(len(x)) for j in range(len(x))), Q(0))


# Verbatim networks of continuum studies/thomson-schur-resistance-gram/verify.py NETWORKS.
F = Q
NETWORKS = [
    ("wheatstone_bridge", 4, [((0, 1), F(2)), ((1, 2), F(3)), ((2, 3), F(5)), ((3, 0), F(7)), ((0, 2), F(11))]),
    ("complete_K4", 4, [((0, 1), F(1, 2)), ((0, 2), F(3, 2)), ((0, 3), F(2)),
                        ((1, 2), F(5, 2)), ((1, 3), F(3)), ((2, 3), F(7, 2))]),
    ("wheel_W5", 5, [((0, 1), F(2)), ((0, 2), F(3)), ((0, 3), F(5)), ((0, 4), F(7)),
                     ((1, 2), F(11)), ((2, 3), F(13)), ((3, 4), F(1, 2)), ((4, 1), F(3, 2))]),
    ("triangular_prism", 6, [((0, 1), F(2)), ((1, 2), F(3)), ((2, 0), F(5)),
                             ((3, 4), F(7)), ((4, 5), F(11)), ((5, 3), F(13)),
                             ((0, 3), F(1, 2)), ((1, 4), F(3, 2)), ((2, 5), F(5, 2))]),
    ("two_shell_ladder", 6, [((0, 1), F(2)), ((1, 2), F(3)), ((2, 3), F(5)), ((3, 0), F(7)),
                             ((0, 4), F(11)), ((2, 5), F(13)), ((4, 5), F(1, 2)), ((1, 4), F(2, 3))]),
]


def run():
    gain_values = []
    for name, n, edges in NETWORKS:
        # Foster's theorem (repo)
        foster = sum((c * r_eff(n, edges, u, w) for (u, w), c in edges), Q(0))
        require(foster == n - 1, f"{name}: Foster sum = n-1")

        for s in range(n):
            for t in range(s + 1, n):
                v, L = harmonic_potential(n, edges, s, t)
                R0 = v[s] - v[t]
                currents = [c * (v[u] - v[w]) for (u, w), c in edges]
                require(sum((ie * ie / c for ie, ((_, _), c) in zip(currents, edges)), Q(0)) == R0,
                        f"{name}: Thomson-Dirichlet energy ({s},{t})")

                # Kron/Schur two-terminal identity (repo)
                Bn, I = [s, t], [i for i in range(n) if i not in (s, t)]
                LBB = [[L[a][b] for b in Bn] for a in Bn]
                LBI = [[L[a][b] for b in I] for a in Bn]
                LIB = [[L[a][b] for b in Bn] for a in I]
                LII = [[L[a][b] for b in I] for a in I]
                Lam = sub(LBB, matmul(matmul(LBI, inverse(LII)), LIB))
                inv = Q(1) / R0
                require(Lam == [[inv, -inv], [-inv, inv]], f"{name}: Kron 2x2 identity ({s},{t})")

                for (u, w), _c in edges:
                    Re = r_eff(n, edges, u, w)
                    d = v[u] - v[w]
                    g_max = d * d / (R0 * Re) if Re != 0 else None
                    require(Re > 0, f"{name}: positive edge resistance ({(u, w)})")
                    require(g_max is not None and 0 <= g_max <= 1,
                            f"{name}: gain ceiling in [0,1] ({(u, w)};{s},{t})")
                    gain_values.append(g_max)
                    prev = None
                    for dc in (Q(3, 7), Q(1, 2), Q(1), Q(5), Q(11)):
                        edges2 = [((a, b), (cc + dc if (a, b) == (u, w) else cc)) for (a, b), cc in edges]
                        R_new = r_eff(n, edges2, s, t)
                        tau = dc * Re
                        require(R_new == R0 - d * d * dc / (1 + tau),
                                f"{name}: Sherman-Morrison exact ({(u, w)};{s},{t};dc={dc})")
                        g = (R0 - R_new) / R0
                        require(g == g_max * tau / (1 + tau),
                                f"{name}: gain envelope formula ({(u, w)};{s},{t};dc={dc})")
                        require(g < g_max and g_max - g < 1 / tau,
                                f"{name}: strict approach to ceiling ({(u, w)};{s},{t};dc={dc})")
                        if prev is not None:
                            require(prev < g, f"{name}: gain strictly increasing in dc ({dc})")
                        prev = g
    # 3-vertex extremality vs 4-vertex interiority
    tri = ("triangle", 3, [((0, 1), F(2)), ((1, 2), F(3)), ((2, 0), F(5))])
    v, _ = harmonic_potential(3, tri[2], 0, 1)
    R0, Re, d = v[0] - v[1], r_eff(3, tri[2], 0, 1), v[0] - v[1]
    g_tri = d * d / (R0 * Re)
    require(g_tri == 1, "triangle terminal edge forces extremal gain ceiling 1")
    n4, e4 = NETWORKS[0][1], NETWORKS[0][2]
    interior = None
    for s in range(n4):
        for t in range(s + 1, n4):
            v, _ = harmonic_potential(n4, e4, s, t)
            R0 = v[s] - v[t]
            for (u, w), _c in e4:
                Re, d = r_eff(n4, e4, u, w), v[u] - v[w]
                g = d * d / (R0 * Re)
                if 0 < g < 1 and interior is None:
                    interior = {"network": "wheatstone_bridge", "s": s, "t": t, "edge": [u, w],
                                "g_max": str(g)}
    require(interior is not None, "four vertices attain an interior gain ceiling")

    # series / parallel exact reductions (graph-rayleigh series-parallel package)
    # edges carry CONDUCTANCE c; series resistances add as 1/c1 + 1/c2, parallel as 1/(c1+c2)
    c1, c2 = Q(2, 3), Q(5, 7)
    chain = ("series", 3, [((0, 1), c1), ((1, 2), c2)])
    par = ("parallel", 2, [((0, 1), c1), ((0, 1), c2)])
    require(r_eff(3, chain[2], 0, 2) == 1 / c1 + 1 / c2, "series resistance 1/c1+1/c2")
    require(r_eff(2, par[2], 0, 1) == 1 / (c1 + c2), "parallel resistance 1/(c1+c2)")

    # matched negative control: a signed conductance breaks positivity / the gain ceiling
    neg_edges = [((0, 1), F(2)), ((1, 2), F(3)), ((2, 3), F(5)), ((3, 0), F(7)), ((0, 2), F(-11))]
    neg_R = [r_eff(4, neg_edges, s, t) for s in range(4) for t in range(s + 1, 4)]
    require(any(r <= 0 for r in neg_R), "signed-conductance control breaks resistance positivity")

    verdict = "PROMOTE_TO_STAGE2" if not FAILURES else "FALSIFIED"
    payload = {
        "probe": PROBE,
        "repo": REPO,
        "target": TARGET,
        "math_source": MATH_SOURCE,
        "transfer_type": "CROSS_THEOREM_BRAID",
        "grade": "N0",
        "verdict": verdict,
        "checks": CHECKS,
        "failures": FAILURES,
        "exact_numbers": {
            "networks": [n for n, _, _ in NETWORKS],
            "gain_ceiling_min": str(min(gain_values)),
            "gain_ceiling_max": str(max(gain_values)),
            "triangle_terminal_gain_ceiling": str(g_tri),
            "four_vertex_interior_witness": interior,
            "foster_theorem": "sum_e c_e R_e = n-1 on all 5 networks",
        },
        "null_controls": {
            "signed_conductance": {"some_resistance_nonpositive": True,
                                    "min_resistance": str(min(neg_R))},
        },
        "kill_gate": {"rule": "any exact mismatch => FALSIFIED", "triggered": bool(FAILURES)},
    }
    blob = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
    payload["payload_sha256"] = hashlib.sha256(blob).hexdigest()
    print(json.dumps(payload, sort_keys=True, indent=2))


if __name__ == "__main__":
    run()
