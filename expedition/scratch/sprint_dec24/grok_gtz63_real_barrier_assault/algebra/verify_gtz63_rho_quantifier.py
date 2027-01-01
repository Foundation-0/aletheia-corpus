#!/usr/bin/env python3
"""Quantifier for the Veronese slack ρ over every unit probe.

ρ(v) = 1 - ||proj_span (v v*)||_F^2.
det G_7 is a different predicate: seven matrices in a 6-dimensional space
are dependent even when the residual ρ(v) is positive.

Run:
  uv run --with sympy python3 -I -B algebra/verify_gtz63_rho_quantifier.py
"""

from __future__ import annotations

import sympy as sp


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise SystemExit("FAIL: " + msg)


def omega():
    return -sp.Rational(1, 2) + sp.I * sp.sqrt(3) / 2


def trine_units():
    w = omega()
    s = sp.sqrt(sp.Rational(2, 3))
    t = 1 / sp.sqrt(3)
    atoms = []
    for j in range(3):
        atoms.append(sp.Matrix([s, 0, sp.expand(t * w**j)]))
    for j in range(3):
        atoms.append(sp.Matrix([0, s, sp.expand(t * w**j)]))
    return atoms


def padded_units():
    w = omega()
    y = sp.sqrt(sp.Rational(2, 3))
    x = 1 / sp.sqrt(3)
    return [
        sp.Matrix([1, 0, 0]),
        sp.Matrix([x, y, 0]),
        sp.Matrix([x, sp.expand(y * w), 0]),
        sp.Matrix([x, sp.expand(y * w**2), 0]),
        sp.Matrix([0, 0, 1]),
        sp.Matrix([0, 0, -1]),
    ]


def hadamard(atoms):
    n = len(atoms)
    M = sp.zeros(n)
    for i in range(n):
        for j in range(i, n):
            ip = sum(sp.conjugate(atoms[i][k]) * atoms[j][k] for k in range(3))
            mij = sp.simplify(sp.re(ip) ** 2 + sp.im(ip) ** 2)
            M[i, j] = M[j, i] = mij
    return M


def column(atoms, v):
    m = sp.zeros(len(atoms), 1)
    for i, u in enumerate(atoms):
        ip = sum(sp.conjugate(u[k]) * v[k] for k in range(3))
        m[i, 0] = sp.simplify(sp.re(ip) ** 2 + sp.im(ip) ** 2)
    return m


def rho_from_gram(M, m):
    """Least-squares residual 1 - m·c for M c ≈ m. Exact on a PSD Gram."""
    # Solve via the Moore-Penrose formula on the image: augment and row-reduce
    # the consistent system after projecting m onto the column space.
    aug = M.row_join(m)
    rref, pivots = aug.rref()
    free = [i for i in range(M.cols) if i not in pivots]
    c = sp.zeros(M.cols, 1)
    for row, p in enumerate(pivots):
        if p == M.cols:
            # m is not in the column space; least squares below.
            break
        c[p, 0] = sp.simplify(rref[row, -1])
    if M.cols in pivots or (m - M * c).norm() != 0 and any(
        sp.simplify(rref[row, -1]) != 0 for row, p in enumerate(pivots) if p == M.cols
    ):
        # Normal equation (M^* M) is just M^2 since M is real symmetric PSD,
        # and M (M c - m) = 0 iff c = pinv m. Use sympy pinv.
        c = sp.simplify(M.pinv() * m)
    residual = sp.simplify(1 - (m.T * c)[0])
    return residual, c


def gram7(M, m):
    n = M.rows
    G = sp.zeros(n + 1)
    G[:n, :n] = M
    G[:n, n] = m
    G[n, :n] = m.T
    G[n, n] = 1
    return sp.factor(sp.simplify(G.det()))


def main() -> None:
    # Trine closed form.
    atoms = trine_units()
    M = hadamard(atoms)
    must(sp.factor(M.det()) == sp.Rational(128, 243), "trine det")
    probes = {
        "110": sp.Matrix([1, 1, 0]) / sp.sqrt(2),
        "101": sp.Matrix([1, 0, 1]) / sp.sqrt(2),
        "011": sp.Matrix([0, 1, 1]) / sp.sqrt(2),
        "111": sp.Matrix([1, 1, 1]) / sp.sqrt(3),
        "zero_probe": sp.Matrix([sp.sqrt(sp.Rational(2, 3)), 0, 1 / sp.sqrt(3)]),
        "e3": sp.Matrix([0, 0, 1]),
    }

    def trine_formula(v):
        a = sp.simplify(sp.re(v[0] * sp.conjugate(v[0])))
        b = sp.simplify(sp.re(v[1] * sp.conjugate(v[1])))
        c = sp.simplify(sp.re(v[2] * sp.conjugate(v[2])))
        return sp.simplify((3 * c - 1) ** 2 / 6 + 2 * a * b)

    for name, v in probes.items():
        m = column(atoms, v)
        rho, _ = rho_from_gram(M, m)
        formula = trine_formula(v)
        det = gram7(M, m)
        print(f"trine {name}: rho {rho} formula {formula} detG7 {det}")
        must(sp.simplify(rho - formula) == 0, f"trine formula {name}")
    must(trine_formula(probes["110"]) == sp.Rational(2, 3), "trine max probe")
    must(trine_formula(probes["zero_probe"]) == 0, "trine has a real zero of rho")
    must(trine_formula(probes["e3"]) == sp.Rational(2, 3), "trine e3")

    # Padded closed form. Spikes are parallel, so rank M <= 5.
    pad = padded_units()
    Mp = hadamard(pad)
    print("padded rank", Mp.rank(), "det", sp.factor(Mp.det()))
    must(Mp.rank() == 5, "padded rank")
    must(sp.simplify(Mp.row(4) - Mp.row(5)) == sp.zeros(1, 6), "parallel spikes")

    def padded_formula(v):
        c = sp.simplify(sp.re(v[2] * sp.conjugate(v[2])))
        return sp.simplify(2 * c * (1 - c))

    for name, v in list(probes.items())[:4]:
        m = column(pad, v)
        rho, _ = rho_from_gram(Mp, m)
        formula = padded_formula(v)
        det = gram7(Mp, m)
        print(f"padded {name}: rho {rho} formula {formula} detG7 {det}")
        must(sp.simplify(rho - formula) == 0, f"padded formula {name}")
        must(det == 0, f"padded detG7 {name}")
    must(padded_formula(probes["110"]) == 0, "padded old probe vanishes")
    must(padded_formula(probes["101"]) == sp.Rational(1, 2), "padded 101")
    must(padded_formula(probes["011"]) == sp.Rational(1, 2), "padded 011")
    must(padded_formula(probes["111"]) == sp.Rational(4, 9), "padded 111")

    # Split tetrahedron: rho is positive on the equality case.
    tetra = [
        sp.Matrix([1, 1, 1]),
        sp.Matrix([1, -1, -1]),
        sp.Matrix([-1, 1, -1]),
        sp.Matrix([-1, 1, -1]),
        sp.Matrix([-1, -1, 1]),
        sp.Matrix([-1, -1, 1]),
    ]
    units = [sp.Matrix([t[i] / sp.sqrt(3) for i in range(3)]) for t in tetra]
    Mt = hadamard(units)
    print("tetra rank", Mt.rank(), "det", sp.factor(Mt.det()))
    must(Mt.rank() == 4, "tetra rank 4")
    for name, v, expect in (
        ("e1", sp.Matrix([1, 0, 0]), sp.Rational(2, 3)),
        ("110", sp.Matrix([1, 1, 0]) / sp.sqrt(2), sp.Rational(1, 6)),
        ("111", sp.Matrix([1, 1, 1]) / sp.sqrt(3), 0),
    ):
        m = column(units, v)
        rho, _ = rho_from_gram(Mt, m)
        det = gram7(Mt, m)
        print(f"tetra {name}: rho {rho} detG7 {det}")
        must(sp.simplify(rho - expect) == 0, f"tetra rho {name}")
        must(det == 0, f"tetra det {name}")
    print("ALL RHO CHECKS PASSED")


if __name__ == "__main__":
    main()
