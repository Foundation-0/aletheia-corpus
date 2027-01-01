#!/usr/bin/env python3
"""Exact and high-precision checks for real-only invariants of GtzWeighted 6 3.

Ground truth is the Lean development in gtz_repo, not the README decimal.
The complex trine's chart value is exactly (2 - sqrt(5)) / 6.

Run:
  uv run --with numpy --with sympy python3 -I -B algebra/verify_gtz63_invariants.py
"""

from __future__ import annotations

import itertools
from fractions import Fraction

import numpy as np
import sympy as sp


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise SystemExit("FAIL: " + msg)


def chart_and_design(atoms: np.ndarray, weights: np.ndarray):
    """atoms: (6, 3) complex or real. weights sum to 1.
    Returns (max λ_min(S_C), max λ_min(W[C]), parseval residual).
    S_C is the unweighted sum of g g^*, matching Gtz.subsetSum / Dominates.
    W = P - diag(t), P_ab = sqrt(t_a t_b) <g_a, g_b>, matching projectionOfDesign.
    """
    atoms = np.asarray(atoms, dtype=np.complex128)
    weights = np.asarray(weights, dtype=np.float64)
    gram_full = atoms @ atoms.conj().T
    parseval = np.zeros((3, 3), dtype=np.complex128)
    for c in range(6):
        g = atoms[c]
        parseval += weights[c] * np.outer(g, g.conj())
    parseval_err = np.linalg.norm(parseval - np.eye(3))
    sqrt_t = np.sqrt(weights)
    P = sqrt_t[:, None] * gram_full * sqrt_t[None, :]
    best_design = -np.inf
    best_chart = -np.inf
    for comb in itertools.combinations(range(6), 3):
        idx = list(comb)
        S = np.zeros((3, 3), dtype=np.complex128)
        for c in idx:
            g = atoms[c]
            S += np.outer(g, g.conj())
        ev_s = np.linalg.eigvalsh(S)
        ev_w = np.linalg.eigvalsh(P[np.ix_(idx, idx)] - np.diag(weights[idx]))
        best_design = max(best_design, float(ev_s[0].real))
        best_chart = max(best_chart, float(ev_w[0].real))
    return best_design, best_chart, float(parseval_err)


def omega_alg():
    """Primitive cube root, as an element of Q(sqrt(-3)), not as a transcendental exp."""
    return -sp.Rational(1, 2) + sp.I * sp.sqrt(3) / 2


def inner(a, b):
    return sp.expand(sum(sp.conjugate(a[k]) * b[k] for k in range(3)))


def abs2_inner(a, b):
    ip = inner(a, b)
    return sp.simplify(sp.re(ip) ** 2 + sp.im(ip) ** 2)


def leverage(a):
    ip = inner(a, a)
    return sp.simplify(sp.re(ip))


def trine_atoms_exact():
    omega = omega_alg()
    sqrt2 = sp.sqrt(2)
    atoms = []
    for j in range(3):
        atoms.append(sp.Matrix([sqrt2, 0, sp.expand(omega**j)]))
    for j in range(3):
        atoms.append(sp.Matrix([0, sqrt2, sp.expand(omega**j)]))
    return atoms


def hadamard_square_units(atoms):
    """M_ij = |<u_i, u_j>|^2 for u = g / ||g||. Real by construction."""
    levs = [leverage(g) for g in atoms]
    n = len(atoms)
    M = sp.zeros(n)
    for i in range(n):
        for j in range(i, n):
            mij = sp.simplify(abs2_inner(atoms[i], atoms[j]) / (levs[i] * levs[j]))
            M[i, j] = mij
            M[j, i] = mij
    return M


def fourth_moment_from_M(M, shares):
    total = 0
    n = M.shape[0]
    for i in range(n):
        for j in range(n):
            total += shares[i] * shares[j] * M[i, j] ** 2
    return sp.simplify(total)


def gram_det_with_probe(M, atoms, probe):
    """7×7 Frobenius Gram of the six unit rank-1 matrices plus probe probe^*.
    Column entries are |<u_i, probe>|^2.
    """
    n = len(atoms)
    levs = [leverage(g) for g in atoms]
    col = sp.zeros(n, 1)
    plev = leverage(probe)
    for i in range(n):
        col[i, 0] = sp.simplify(abs2_inner(atoms[i], probe) / (levs[i] * plev))
    G = sp.zeros(n + 1)
    G[:n, :n] = M
    G[:n, n] = col
    G[n, :n] = col.T
    G[n, n] = 1
    return sp.factor(sp.simplify(G.det())), col


def tie_leg_parts(atoms, triple):
    """Return (minor_sum, det(Gram-I), Re T, |T|^2, product of the three |β|^2).

    minor_sum is e_2 of the three principal 2×2 minors of Gram(g)-I, i.e.
    Gtz.discriminantMinorSum. det is Gtz.discriminantTie. Over R, Re T = ±|T|.
    """
    gs = [atoms[i] for i in triple]
    lev = [leverage(g) for g in gs]
    beta = [[inner(gs[a], gs[b]) for b in range(3)] for a in range(3)]
    exc = [lev[i] - 1 for i in range(3)]
    minor = 0
    for a, b in ((0, 1), (0, 2), (1, 2)):
        minor += exc[a] * exc[b] - sp.simplify(beta[a][b] * beta[b][a])
    T = sp.expand(beta[0][1] * beta[1][2] * beta[2][0])
    G = sp.eye(3)
    for a in range(3):
        for b in range(3):
            G[a, b] = beta[a][b] - (1 if a == b else 0)
    det = sp.simplify(sp.expand(G.det()))
    mod_prod = sp.simplify(
        abs2_inner(gs[0], gs[1]) * abs2_inner(gs[1], gs[2]) * abs2_inner(gs[2], gs[0])
    )
    return (
        sp.simplify(minor),
        det,
        sp.simplify(sp.re(T)),
        sp.simplify(sp.re(T) ** 2 + sp.im(T) ** 2),
        mod_prod,
    )


def heron_defect(atoms, labels):
    """Five vectors labels = (base, a, b, c, d).
    x = [base a b][base c d], y = [base a c][base b d], z = [base a d][base b c].
    Over C, x - y + z = 0 still. Defect
        4(|x|^2|y|^2 + |y|^2|z|^2 + |z|^2|x|^2) - (|x|^2 + |y|^2 + |z|^2)^2
    vanishes iff the three complex products are arg-aligned (real Heron equality).
    """
    def bracket(i, j, k):
        return sp.expand(sp.Matrix.hstack(atoms[i], atoms[j], atoms[k]).det())

    pairs = (
        (labels[0], labels[1], labels[2]),
        (labels[0], labels[3], labels[4]),
        (labels[0], labels[1], labels[3]),
        (labels[0], labels[2], labels[4]),
        (labels[0], labels[1], labels[4]),
        (labels[0], labels[2], labels[3]),
    )
    mats = [bracket(*ijk) for ijk in pairs]
    x = sp.expand(mats[0] * mats[1])
    y = sp.expand(mats[2] * mats[3])
    z = sp.expand(mats[4] * mats[5])
    rel = sp.simplify(x - y + z)
    def nrm2(v):
        return sp.simplify(sp.re(v) ** 2 + sp.im(v) ** 2)
    nx, ny, nz = nrm2(x), nrm2(y), nrm2(z)
    defect = sp.factor(sp.simplify(4 * (nx * ny + ny * nz + nz * nx) - (nx + ny + nz) ** 2))
    return rel, defect, nx, ny, nz


def sign_lift_census():
    """Gauge-fixed real sign lifts of the trine modulus matrix.
    Diagonal 3, within-trine off-diagonal sqrt(3), across 1.
    Fix signs of edges (0,1),(0,2),(0,3),(0,4),(0,5) to +1. Free: the other 10.
    """
    sqrt3 = np.sqrt(3.0)
    free_edges = [
        (1, 2),
        (1, 3),
        (1, 4),
        (1, 5),
        (2, 3),
        (2, 4),
        (2, 5),
        (3, 4),
        (3, 5),
        (4, 5),
    ]
    within = {(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)}

    def entry(i, j):
        if i == j:
            return 3.0
        a, b = (i, j) if i < j else (j, i)
        return sqrt3 if (a, b) in within else 1.0

    psd = 0
    psd_rank3 = 0
    min_tail_among_psd = np.inf
    # largest absolute 4x4 minor, then the min of that over PSD lifts
    min_max_minor = np.inf
    quads = list(itertools.combinations(range(6), 4))
    for mask in range(1 << 10):
        G = np.zeros((6, 6))
        for i in range(6):
            G[i, i] = 3.0
        for i, j in ((0, 1), (0, 2), (0, 3), (0, 4), (0, 5)):
            G[i, j] = G[j, i] = entry(i, j)
        for bit, (i, j) in enumerate(free_edges):
            sign = 1.0 if (mask >> bit) & 1 else -1.0
            G[i, j] = G[j, i] = sign * entry(i, j)
        ev = np.linalg.eigvalsh(G)
        if ev[0] >= -1e-8:
            psd += 1
            tail = ev[2]  # third-smallest; rank<=3 and PSD means ev[0]=ev[1]=ev[2]=0
            # rank <= 3 means at least 3 eigenvalues ~ 0, i.e. ev[2] ~ 0
            if ev[2] <= 1e-6:
                psd_rank3 += 1
            min_tail_among_psd = min(min_tail_among_psd, float(ev[2]))
            max_minor = 0.0
            for rows in quads:
                for cols in quads:
                    sub = G[np.ix_(rows, cols)]
                    max_minor = max(max_minor, abs(np.linalg.det(sub)))
            min_max_minor = min(min_max_minor, max_minor)
    return psd, psd_rank3, min_tail_among_psd, min_max_minor


def window_chart_objective():
    """Real window chart of ClassRouteCost.lean. Returns (chart objective, active value)."""
    B = np.array(
        [
            [-1, -1, 1, 1, 1, 0],
            [-1, 0, -1, -1, 1, -1],
            [1, -1, 0, -1, 1, 1],
            [1, -1, -1, 1, 0, -1],
            [1, 1, 1, 0, 1, -1],
            [0, -1, 1, -1, -1, -1],
        ],
        dtype=float,
    )
    scale = np.sqrt(5.0) / 10.0
    P = 0.5 * np.eye(6) + scale * B
    w = np.array(
        [
            1 / 6 - np.sqrt(5) / 30,
            1 / 6 - np.sqrt(5) / 30,
            1 / 6 - np.sqrt(5) / 30,
            1 / 6 + np.sqrt(5) / 15,
            1 / 6 + np.sqrt(5) / 15,
            1 / 6 - np.sqrt(5) / 30,
        ]
    )
    W = P - np.diag(w)
    best = -np.inf
    active = []
    for comb in itertools.combinations(range(6), 3):
        idx = list(comb)
        ev = np.linalg.eigvalsh(W[np.ix_(idx, idx)])
        lam = float(ev[0])
        best = max(best, lam)
        active.append((comb, lam))
    return best, P, w, active


def icosa_atoms_numeric():
    s5 = np.sqrt(5.0)
    radius = 3 * s5 / 5
    short = np.sqrt((3 - radius) / 2)
    long = np.sqrt((3 + radius) / 2)
    return np.array(
        [
            [short, long, 0],
            [-short, long, 0],
            [0, short, long],
            [0, -short, long],
            [long, 0, short],
            [long, 0, -short],
        ],
        dtype=float,
    )


def main() -> None:
    sqrt5 = sp.sqrt(5)
    chart_exact = sp.simplify((2 - sqrt5) / 6)
    chart_float = float(chart_exact)
    design_exact = sp.simplify(3 - sqrt5)
    print("EXACT trine chart value (2-sqrt(5))/6 =", chart_exact, "≈", f"{chart_float:.12f}")
    print("trine chart is (2-sqrt(5))/6. The README decimal -0.0137 is the padded-SIC chart.")
    must(abs(chart_float + 0.039344662916) < 1e-12, "chart float drifted")

    atoms = trine_atoms_exact()
    # numeric evaluator cross-check
    atoms_n = np.array([[complex(z) for z in g] for g in atoms], dtype=np.complex128)
    weights = np.full(6, 1 / 6)
    best_s, best_w, perr = chart_and_design(atoms_n, weights)
    print(f"numeric trine: λ_min max S = {best_s:.12f}  chart = {best_w:.12f}  parseval {perr:.3e}")
    must(abs(best_s - float(design_exact)) < 1e-9, "design margin mismatch")
    must(abs(best_w - chart_float) < 1e-9, "chart mismatch")
    must(perr < 1e-9, "parseval")

    M = hadamard_square_units(atoms)
    print("Hadamard-square M (unit directions) =")
    sp.pprint(M)
    detM = sp.simplify(M.det())
    print("det M =", detM)
    shares = [sp.Rational(1, 2)] * 6
    Ms = M * sp.Matrix(shares)
    print("M s - 1 =", sp.simplify(Ms - sp.ones(6, 1)))
    must(sp.simplify(Ms - sp.ones(6, 1)) == sp.zeros(6, 1), "M s = 1 failed on trine (field-blind identity)")

    fm = fourth_moment_from_M(M, shares)
    print("fourth moment =", fm, "vs 9/5 =", sp.Rational(9, 5), "gap", sp.simplify(fm - sp.Rational(9, 5)))
    must(fm == sp.Rational(17, 9), f"expected 17/9, got {fm}")
    must(fm > sp.Rational(9, 5), "fourth moment should sit strictly above the real floor")

    probe = sp.Matrix([1, 1, 0]) / sp.sqrt(2)
    detG7, col = gram_det_with_probe(M, atoms, probe)
    print("probe column |<u_i,v>|^2 =", [col[i, 0] for i in range(6)])
    print("det G7 =", detG7)
    # Schur slack ρ = 1 - m^T M^{-1} m, det G7 = det(M) * ρ
    Minv = sp.simplify(M.inv())
    mvec = sp.Matrix([col[i, 0] for i in range(6)])
    rho = sp.simplify(1 - (mvec.T * Minv * mvec)[0])
    print("Schur slack ρ(v) =", rho, "≈", float(rho))
    print("det(M)*ρ =", sp.simplify(detM * rho))
    must(detG7 != 0, "G7 vanished; separator failed")
    must(rho != 0, "Schur slack vanished")

    # icosahedron: ρ must vanish, fourth moment must equal 9/5, chart positive
    ico = icosa_atoms_numeric()
    ico_s, ico_w, ico_p = chart_and_design(ico, weights)
    margin = 2 - 3 / np.sqrt(5)
    print(f"icosa: λ_min max S = {ico_s:.12f}  (1+margin)={1+margin:.12f}  chart={ico_w:.12f}  parseval {ico_p:.3e}")
    must(abs(ico_s - (1 + margin)) < 1e-8, "icosa margin")
    must(ico_w > 0, "icosa chart should be positive")
    must(ico_p < 1e-8, "icosa parseval")

    # exact icosa M and ρ
    s5 = sp.sqrt(5)
    radius = 3 * s5 / 5
    short = sp.sqrt((3 - radius) / 2)
    long = sp.sqrt((3 + radius) / 2)
    ico_exact = [
        sp.Matrix([short, long, 0]),
        sp.Matrix([-short, long, 0]),
        sp.Matrix([0, short, long]),
        sp.Matrix([0, -short, long]),
        sp.Matrix([long, 0, short]),
        sp.Matrix([long, 0, -short]),
    ]
    Mico = hadamard_square_units(ico_exact)
    det_ico = sp.simplify(Mico.det())
    print("icosa det M =", det_ico)
    # every off-diagonal of unit Hadamard square is 1/5
    for i in range(6):
        for j in range(6):
            target = 1 if i == j else sp.Rational(1, 5)
            must(sp.simplify(Mico[i, j] - target) == 0, f"icosa M[{i},{j}]")
    detG7_ico, _ = gram_det_with_probe(Mico, ico_exact, probe)
    print("icosa det G7 =", sp.simplify(detG7_ico))
    must(sp.simplify(detG7_ico) == 0, "icosa G7 must vanish")
    fm_ico = fourth_moment_from_M(Mico, shares)
    print("icosa fourth moment =", fm_ico)
    must(fm_ico == sp.Rational(9, 5), "icosa should attain the real 2-design floor")

    # triple product gap on a binding mixed triple (0,1,3)
    minor, det, reT, absT2, mod_prod = tie_leg_parts(atoms, (0, 1, 3))
    print("mixed triple (0,1,3): minor_sum =", minor)
    print("  det(Gram-I) =", det, " Re T =", reT, " |T|^2 =", absT2, " mod product =", mod_prod)
    must(minor == 7, f"minor sum {minor}")
    must(det == -2, f"det {det}")
    must(reT == 0, f"Re T {reT}")
    must(absT2 == 3, f"|T|^2 {absT2}")
    gap = sp.simplify(2 * sp.sqrt(mod_prod) - 2 * sp.Abs(reT))
    print("  algebraic tie-leg gap 2(|T|-|Re T|) =", gap)
    avatar = sp.simplify(det + 2 * sp.sqrt(mod_prod))
    print("  real-positive avatar det =", avatar, "≈", float(avatar))
    must(avatar > 0, "avatar should be positive")

    # coplanar triple (0,1,2): eigenvalue 0, det at s=1 is det(diag(6,0,3)-I) = 5*(-1)*2 = -10
    minor_c, det_c, re_c, abs_c, mod_c = tie_leg_parts(atoms, (0, 1, 2))
    print("coplanar (0,1,2): minor =", minor_c, " det =", det_c, " ReT =", re_c, " |T|^2 =", abs_c)

    # (0,1,2,3,4) is degenerate: [0,1,2] = 0 because the left trine is coplanar,
    # so the Heron equality holds for a trivial reason. Scan every ordered
    # 5-tuple and keep a nondegenerate one.
    best_defect = None
    best_labels = None
    nonzero_defects = []
    for labels in itertools.combinations(range(6), 5):
        for base_pos in range(5):
            ordered = (labels[base_pos],) + labels[:base_pos] + labels[base_pos + 1 :]
            rel_h, defect_h, nx, ny, nz = heron_defect(atoms, ordered)
            must(rel_h == 0, f"GP failed on {ordered}")
            if defect_h != 0 and best_defect is None:
                best_defect = defect_h
                best_labels = ordered
                print("Heron nondegenerate", ordered)
                print("  |x|^2,|y|^2,|z|^2 =", nx, ny, nz)
                print("  defect =", defect_h)
            if defect_h != 0:
                nonzero_defects.append(defect_h)
    print(f"nondegenerate Heron 5-tuples: {len(nonzero_defects)}")
    must(best_defect is not None, "every trine 5-tuple was Heron-degenerate")
    must(best_defect != 0, "Heron defect should be strictly positive on a generic trine 5-tuple")

    # same five indices on the icosahedron must have defect 0
    rel_i, def_i, *_ = heron_defect(ico_exact, (0, 1, 2, 3, 4))
    print("icosa Heron relation =", sp.simplify(rel_i), " defect =", sp.simplify(def_i))
    must(sp.simplify(rel_i) == 0, "icosa GP")
    must(sp.simplify(def_i) == 0, "icosa Heron defect must vanish")

    print("sign-lift census (1024 gauge-fixed)...")
    psd, psd_rank3, tail, max_minor = sign_lift_census()
    print(f"  PSD: {psd}/1024   PSD and rank<=3: {psd_rank3}/1024")
    print(f"  min third-eigenvalue among PSD: {tail:.6f}")
    print(f"  min over PSD of max |4x4 minor|: {max_minor:.6f}")
    must(psd_rank3 == 0, "a real rank-3 lift exists")
    must(tail > 1.0, "PSD lifts are too close to rank 3")

    best_window, P, w, _active = window_chart_objective()
    idem = np.linalg.norm(P @ P - P)
    print(f"real window chart: idempotence err {idem:.3e}  chart objective (MAX λ_min) = {best_window:.12f}")
    print(f"  stationary active value (2-sqrt5)/6 = {chart_float:.12f}")
    must(idem < 1e-9, "window chart not a projection")
    must(best_window >= -1e-9, "real window chart objective went negative")
    print("  window chart objective is nonnegative: the real stationary datum is inadmissible as an argmax.")

    # Adjugate, swap contraction, polarity, tetra tie sign, determinant scaling.
    J3 = sp.ones(3)
    Pblk = sp.Rational(64, 81) * sp.eye(3) + sp.Rational(-112, 729) * J3
    Rblk = sp.Rational(-16, 729) * J3
    adj = sp.BlockMatrix([[Pblk, Rblk], [Rblk, Pblk]]).as_explicit()
    must(sp.simplify(M * adj - detM * sp.eye(6)) == sp.zeros(6), "trine adjugate")
    ones6 = sp.ones(6, 1)
    anti = sp.Matrix([1, 1, 1, -1, -1, -1])
    perp = sp.Matrix([1, -1, 0, 0, 0, 0])
    must(sp.simplify(M * ones6 - 2 * ones6) == sp.zeros(6, 1), "M eigenvalue 2")
    must(sp.simplify(M * anti - sp.Rational(4, 3) * anti) == sp.zeros(6, 1), "M eigenvalue 4/3")
    must(sp.simplify(M * perp - sp.Rational(2, 3) * perp) == sp.zeros(6, 1), "M eigenvalue 2/3")
    J6 = sp.ones(6)
    Mico_closed = sp.Rational(4, 5) * sp.eye(6) + sp.Rational(1, 5) * J6
    adj_ico = sp.Rational(256, 3125) * (10 * sp.eye(6) - J6)
    must(
        sp.simplify(Mico_closed * adj_ico - sp.Rational(2048, 3125) * sp.eye(6)) == sp.zeros(6),
        "icosa adjugate",
    )
    must(sp.Integer(9) ** 6 * sp.Rational(256, 729) == 186624, "det scaling")

    def bilinear_swap(gs, shares_):
        total = 0
        for g, s in zip(gs, shares_):
            lev = leverage(g)
            acc = sum((g[i] / sp.sqrt(lev)) ** 2 for i in range(3))
            total += s * sp.expand(acc**2)
        return sp.simplify(sp.expand(total))

    swap_trine = bilinear_swap(atoms, shares)
    print("trine bilinear swap σ =", swap_trine)
    must(swap_trine == sp.Rational(4, 3), "trine swap")
    tetra = [
        sp.Matrix([1, 1, 1]),
        sp.Matrix([1, -1, -1]),
        sp.Matrix([-1, 1, -1]),
        sp.Matrix([-1, -1, 1]),
    ]
    swap_tetra = bilinear_swap(tetra, [sp.Rational(3, 4)] * 4)
    must(swap_tetra == 3, "real swap on the tetrahedron")
    Gram_tet = sp.Matrix(3, 3, lambda i, j: (tetra[i].T * tetra[j])[0])
    must(sp.simplify((Gram_tet - sp.eye(3)).det()) == 0, "tetra tie determinant")
    Q_trine = sp.diag(sp.Rational(1, 2), sp.Rational(1, 2), -1)
    for g in atoms:
        lev = leverage(g)
        u = sp.Matrix([g[i] / sp.sqrt(lev) for i in range(3)])
        val = sp.simplify(sp.expand((u.conjugate().T * Q_trine * u)[0]))
        must(val == 0, "trine polarity")
    Q_tetra = sp.diag(1, 1, -2)
    for v in tetra:
        must(sp.simplify((v.T * Q_tetra * v)[0]) == 0, "tetra conic")
    re_pos = 0
    for comb in itertools.combinations(range(6), 3):
        gs = [atoms[i] for i in comb]
        T = sp.expand(inner(gs[0], gs[1]) * inner(gs[1], gs[2]) * inner(gs[2], gs[0]))
        if sp.simplify(sp.re(T)) > 0:
            re_pos += 1
    print("trine triples with Re T > 0:", re_pos)
    must(re_pos == 0, "trine positive Bargmann count")

    # record a machine-readable summary for the spec
    summary = {
        "chart_exact": str(chart_exact),
        "fourth_moment": str(fm),
        "fourth_gap_above_9_5": str(sp.simplify(fm - sp.Rational(9, 5))),
        "det_M_trine": str(detM),
        "det_G7": str(detG7),
        "schur_rho": str(rho),
        "heron_labels": str(best_labels),
        "heron_defect": str(best_defect),
        "tie_gap": str(gap),
        "avatar_det": str(avatar),
        "psd_lifts": psd,
        "psd_rank3": psd_rank3,
        "window_chart_objective": best_window,
        "trine_swap": str(swap_trine),
        "det_scale_186624": 186624,
        "trine_ReT_positive": re_pos,
    }
    print("SUMMARY")
    for k, v in summary.items():
        print(f"  {k}: {v}")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
