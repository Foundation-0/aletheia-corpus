#!/usr/bin/env python3
"""Exact residuals, swap contraction, and Bargmann signs on the tie locus.

Independent of algebra/verify_gtz63_invariants.py. Prints a JSON object.
"""

from __future__ import annotations

import itertools
import json
import sys
from pathlib import Path

extra = Path("/tmp/gtz_py")
if extra.is_dir():
    sys.path.insert(0, str(extra))

import sympy as sp

TRIPLES = list(itertools.combinations(range(6), 3))


def leverage(v):
    return sp.simplify(sum(sp.conjugate(v[i]) * v[i] for i in range(3)))


def rho_det(atoms, probe):
    """Projection residual and det of the 7x7 overlap Gram."""
    levs = [leverage(g) for g in atoms]
    plev = leverage(probe)
    n = len(atoms)
    M = sp.zeros(n)
    for i in range(n):
        for j in range(i, n):
            ip = sum(sp.conjugate(atoms[i][k]) * atoms[j][k] for k in range(3))
            mij = sp.simplify(sp.conjugate(ip) * ip / (levs[i] * levs[j]))
            M[i, j] = mij
            M[j, i] = mij
    m = sp.zeros(n, 1)
    for i in range(n):
        ip = sum(sp.conjugate(atoms[i][k]) * probe[k] for k in range(3))
        m[i, 0] = sp.simplify(sp.conjugate(ip) * ip / (levs[i] * plev))
    # Moore-Penrose via the eigendecomposition of a real symmetric Gram.
    # M is real symmetric for these designs.
    Mr = sp.Matrix(n, n, lambda i, j: sp.simplify(sp.re(M[i, j])))
    rank = int(Mr.rank())
    quad = sp.simplify((m.T * Mr.pinv() * m)[0])
    rho = sp.simplify(1 - quad)
    G = sp.zeros(7)
    G[:6, :6] = Mr
    G[:6, 6] = m
    G[6, :6] = m.T
    G[6, 6] = 1
    det_g = sp.factor(sp.simplify(G.det()))
    det_m = sp.factor(sp.simplify(Mr.det()))
    return {
        "rho": str(rho),
        "det_g7": str(det_g),
        "det_M": str(det_m),
        "rank": rank,
    }


def sigma_of(atoms, weights):
    total = 0
    modulus = 0
    shares = []
    for c, g in enumerate(atoms):
        lev = leverage(g)
        s = sp.simplify(weights[c] * lev)
        shares.append(s)
        acc = sp.simplify(sum((g[i] ** 2) / lev for i in range(3)))
        total += sp.simplify(s * acc**2)
        modulus += sp.simplify(s * sp.conjugate(acc) * acc)
    return {
        "sigma": str(sp.simplify(sp.expand(total))),
        "modulus": str(sp.simplify(sp.expand(modulus))),
        "share_sum": str(sp.simplify(sum(shares))),
    }


def bargmann_census(atoms):
    """Sign of β_ab β_bc β_ca against λ_min(S_C) - 1."""
    pos_high = pos_low = neg_high = neg_low = 0
    active_signs = []
    zero_signs = []
    for comb in TRIPLES:
        gs = [atoms[i] for i in comb]
        S = sp.zeros(3)
        for g in gs:
            S += g * g.T
        S = sp.simplify(S)
        # λ_min = 1 iff det(S - I) = 0 and S is singular-shifted PSD.
        gap = sp.simplify(sp.factor((S - sp.eye(3)).det()))
        dots = []
        pairs = ((0, 1), (1, 2), (2, 0))
        for a, b in pairs:
            dots.append(sp.simplify(gs[a].dot(gs[b])))
        tee = sp.factor(sp.simplify(dots[0] * dots[1] * dots[2]))
        tee_n = complex(sp.N(tee))
        if abs(tee_n) < 1e-12:
            sign = 0
        else:
            sign = 1 if tee_n.real > 0 else -1
        det_s = sp.factor(sp.simplify(S.det()))
        if det_s == 0:
            bucket = "low"
        elif gap == 0:
            bucket = "high"
        else:
            lam = min(S.eigenvals(), key=lambda z: complex(sp.N(z)).real)
            bucket = "high" if abs(complex(sp.N(lam)).real - 1) < 1e-9 else "low"
        if sign > 0 and bucket == "high":
            pos_high += 1
        elif sign > 0 and bucket == "low":
            pos_low += 1
        elif sign < 0 and bucket == "high":
            neg_high += 1
        elif sign < 0 and bucket == "low":
            neg_low += 1
        rec = {"C": list(comb), "sign": int(sign), "det_S": str(det_s), "det_S_minus_I": str(gap)}
        (zero_signs if det_s == 0 else active_signs).append(rec)
    return {
        "pos_high": pos_high,
        "pos_low": pos_low,
        "neg_high": neg_high,
        "neg_low": neg_low,
        "n_active": len(active_signs),
        "n_zero": len(zero_signs),
        "active_all_negative": all(r["sign"] < 0 for r in active_signs),
        "zero_all_positive": all(r["sign"] > 0 for r in zero_signs),
        "active_sign_tally": sorted({r["sign"] for r in active_signs}),
        "zero_sign_tally": sorted({r["sign"] for r in zero_signs}),
    }


def tetra_atoms():
    return [
        sp.Matrix([1, 1, 1]),
        sp.Matrix([1, -1, -1]),
        sp.Matrix([-1, 1, -1]),
        sp.Matrix([-1, -1, 1]),
    ]


def split_tetra():
    dirs = tetra_atoms()
    index = [0, 1, 2, 2, 3, 3]
    atoms = [dirs[i] for i in index]
    a = sp.Rational(1, 8)
    b = sp.Rational(1, 12)
    weights = [sp.Rational(1, 4), sp.Rational(1, 4), a, sp.Rational(1, 4) - a, b, sp.Rational(1, 4) - b]
    return atoms, weights


def tie_c():
    s = sp.sqrt
    atoms = [
        sp.Matrix([2, 0, s(3) / 3]),
        sp.Matrix([0, 0, -s(15) / 3]),
        sp.Matrix([1, s(3), -s(3) / 3]),
        sp.Matrix([0, 0, s(15) / 3]),
        sp.Matrix([-1, s(3), s(3) / 3]),
        sp.Matrix([0, 0, s(15) / 3]),
    ]
    return atoms, [sp.Rational(1, 6)] * 6


def tie_d():
    s = sp.sqrt
    a = s(2) * s(3) * s(5) / 6
    b = s(2) * s(3) / 2
    atoms = [
        sp.Matrix([a, b, 0]),
        sp.Matrix([a, -b, 0]),
        sp.Matrix([a, -b, 0]),
        sp.Matrix([a, b, 0]),
        sp.Matrix([2 * s(3) / 3, 0, s(3)]),
        sp.Matrix([2 * s(3) / 3, 0, -s(3)]),
    ]
    return atoms, [sp.Rational(1, 6)] * 6


def tie_b():
    s = sp.sqrt
    atoms = [
        sp.Matrix([s(3) * s(5) / 3, 0, 0]),
        sp.Matrix([s(3) * s(5) / 3, 0, 0]),
        sp.Matrix([-(s(2) * s(3) / 3), s(3), 0]),
        sp.Matrix([s(2) * s(3) / 3, 0, s(3)]),
        sp.Matrix([s(2) * s(3) / 3, s(3), 0]),
        sp.Matrix([-(s(2) * s(3) / 3), 0, s(3)]),
    ]
    return atoms, [sp.Rational(1, 6)] * 6


def trine():
    omega = -sp.Rational(1, 2) + sp.I * sp.sqrt(3) / 2
    s2 = sp.sqrt(2)
    atoms = []
    for j in range(3):
        atoms.append(sp.Matrix([s2, 0, sp.expand(omega**j)]))
    for j in range(3):
        atoms.append(sp.Matrix([0, s2, sp.expand(omega**j)]))
    return atoms, [sp.Rational(1, 6)] * 6


def padded():
    omega = -sp.Rational(1, 2) + sp.I * sp.sqrt(3) / 2
    top = sp.sqrt(2)
    side = sp.sqrt(sp.Rational(2, 3))
    wave = sp.sqrt(sp.Rational(4, 3))
    sic = [
        sp.Matrix([top, 0]),
        sp.Matrix([side, wave]),
        sp.Matrix([side, sp.simplify(wave * omega)]),
        sp.Matrix([side, sp.simplify(wave * omega**2)]),
    ]
    scale = sp.sqrt(sp.Rational(10, 9))
    atoms = []
    for c in range(4):
        atoms.append(sp.Matrix([sp.simplify(scale * sic[c][0]), sp.simplify(scale * sic[c][1]), 0]))
    spike = sp.sqrt(10)
    atoms.append(sp.Matrix([0, 0, spike]))
    atoms.append(sp.Matrix([0, 0, -spike]))
    weights = [sp.Rational(9, 40)] * 4 + [sp.Rational(1, 20), sp.Rational(1, 20)]
    return atoms, weights


def main():
    probes = {
        "e1": sp.Matrix([1, 0, 0]),
        "v110": sp.Matrix([1, 1, 0]) / sp.sqrt(2),
        "v101": sp.Matrix([1, 0, 1]) / sp.sqrt(2),
        "v011": sp.Matrix([0, 1, 1]) / sp.sqrt(2),
        "v111": sp.Matrix([1, 1, 1]) / sp.sqrt(3),
        "e3": sp.Matrix([0, 0, 1]),
        "real_killer": sp.Matrix([sp.sqrt(sp.Rational(2, 3)), 0, 1 / sp.sqrt(3)]),
    }
    tetra, tw = split_tetra()
    tri, trw = trine()
    pad, pw = padded()
    out = {"tetra": {}, "trine": {}, "padded": {}, "sigma": {}, "bargmann": {}}
    for name, vec in probes.items():
        if name in ("e1", "v110", "v111", "v101"):
            out["tetra"][name] = rho_det(tetra, vec)
        if name in ("v110", "e3", "v101", "real_killer"):
            out["trine"][name] = rho_det(tri, vec)
        if name in ("v110", "v101", "v011", "v111", "e1"):
            out["padded"][name] = rho_det(pad, vec)
    out["sigma"]["tetra"] = sigma_of(tetra, tw)
    out["sigma"]["trine"] = sigma_of(tri, trw)
    out["sigma"]["padded"] = sigma_of(pad, pw)
    for label, builder in (("C", tie_c), ("D", tie_d), ("B", tie_b), ("tetra", split_tetra)):
        atoms, weights = builder()
        out["bargmann"][label] = bargmann_census(atoms)
        out["sigma"][label] = sigma_of(atoms, weights)
    text = json.dumps(out, indent=2)
    path = Path(__file__).with_name("probe_residual_exact.json")
    path.write_text(text)
    print(text)


if __name__ == "__main__":
    main()
