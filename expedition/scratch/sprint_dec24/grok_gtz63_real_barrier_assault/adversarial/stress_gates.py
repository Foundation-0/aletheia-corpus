#!/usr/bin/env python3
"""Independent stress test of the three real-only gates for GtzWeighted 6 3.

Does not import algebra/verify_gtz63_invariants.py. Formulas are the ones
stated on the board (Veronese-Schur slack, tie leg, Grassmann-Plucker Heron
defect) and are checked against exact rationals on trineDesign and on the
icosahedron, then against 10_000+ real frames.

Gates:
  rho(v) = 1 - m^T M^{-1} m,  M_ij = |<u_i, u_j>|^2,  m_i = |<u_i, v>|^2,
  u = g / ||g||.  det G_7 = det of the 7x7 Frobenius Gram of the six unit
  rank-1 matrices plus v v^*.
  Heron defect of products x, y, z of 3x3 brackets on a 5-tuple:
  4(|x|^2|y|^2 + |y|^2|z|^2 + |z|^2|x|^2) - (|x|^2 + |y|^2 + |z|^2)^2.
"""

from __future__ import annotations

import itertools
import json
import sys
import time
from fractions import Fraction

import numpy as np

sys.path.insert(0, "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_gtz63_real_barrier_assault/adversarial")
import gtz63_eval as ev


PROBE = np.array([1.0, 1.0, 0.0]) / np.sqrt(2.0)
PROBE_E1 = np.array([1.0, 0.0, 0.0])
PROBE_V101 = np.array([1.0, 0.0, 1.0]) / np.sqrt(2.0)
PROBE_V011 = np.array([0.0, 1.0, 1.0]) / np.sqrt(2.0)
PROBE_V111 = np.ones(3) / np.sqrt(3.0)
PROBE_E3 = np.array([0.0, 0.0, 1.0])
PROBE_SET = np.stack([PROBE, PROBE_E1, PROBE_V101, PROBE_V011, PROBE_V111, PROBE_E3])
PROBE_NAMES = ["v110", "e1", "v101", "v011", "v111", "e3"]
# Ordered 5-tuples (base, a, b, c, d). Includes the trine witness and the
# icosahedral tuple named on the board.
TUPLES = [
    (3, 0, 1, 2, 4),
    (0, 1, 2, 3, 4),
    (0, 1, 2, 3, 5),
    (1, 0, 2, 3, 4),
    (2, 0, 1, 3, 5),
    (4, 0, 1, 2, 5),
    (5, 0, 1, 2, 3),
    (0, 2, 4, 1, 3),
    (1, 2, 4, 0, 5),
    (2, 3, 5, 0, 1),
    (3, 1, 4, 0, 2),
    (4, 1, 5, 0, 2),
    (5, 2, 3, 0, 1),
    (0, 1, 3, 2, 4),
    (1, 3, 5, 0, 2),
    (2, 4, 5, 0, 1),
]


def _bracket_batch(atoms: np.ndarray, i: int, j: int, k: int) -> np.ndarray:
    """det with columns atoms[:, i], atoms[:, j], atoms[:, k]. atoms (N,6,3)."""
    cols = np.stack([atoms[:, i], atoms[:, j], atoms[:, k]], axis=-1)
    return np.linalg.det(cols)


def heron_batch(atoms: np.ndarray, labels) -> tuple[np.ndarray, np.ndarray]:
    """Return (Grassmann-Plucker alternating sum, Heron defect) for each frame."""
    s, a, b, c, d = labels
    b_sab = _bracket_batch(atoms, s, a, b)
    b_scd = _bracket_batch(atoms, s, c, d)
    b_sac = _bracket_batch(atoms, s, a, c)
    b_sbd = _bracket_batch(atoms, s, b, d)
    b_sad = _bracket_batch(atoms, s, a, d)
    b_sbc = _bracket_batch(atoms, s, b, c)
    x = b_sab * b_scd
    y = b_sac * b_sbd
    z = b_sad * b_sbc
    rel = x - y + z
    nx = np.abs(x) ** 2
    ny = np.abs(y) ** 2
    nz = np.abs(z) ** 2
    defect = 4.0 * (nx * ny + ny * nz + nz * nx) - (nx + ny + nz) ** 2
    return rel.real, defect.real


def schur_batch(atoms: np.ndarray, probes: np.ndarray) -> dict:
    """rho, det M, det G_7 for several real unit probes.

    atoms (N,6,3) real. probes (P,3).
    """
    lev = np.linalg.norm(atoms, axis=2)
    lev = np.maximum(lev, 1e-30)
    units = atoms / lev[:, :, None]
    gram = np.einsum("nik,njk->nij", units, units)
    moment = gram * gram
    eigs = np.linalg.eigvalsh(moment)
    min_eig = eigs[:, 0]
    sign, logdet = np.linalg.slogdet(moment)
    det_m = sign * np.exp(np.clip(logdet, -80.0, 80.0))
    # Projection residual stays defined when M is singular:
    # ρ = 1 - ||proj_span(v v^T)||_F^2 = 1 - m^T M^+ m.
    pinverse = np.linalg.pinv(moment, rcond=1e-10)
    out_rho = []
    out_g7 = []
    for probe in probes:
        m = np.einsum("nik,k->ni", units, probe) ** 2
        solved = np.einsum("nij,nj->ni", pinverse, m)
        rho = 1.0 - np.einsum("ni,ni->n", m, solved)
        # det([[M, m], [m^T, 1]]) = det(M) * ρ when M is invertible.
        # On a real frame the 7×7 determinant vanishes for every probe,
        # including the probes where the residual is positive.
        block = np.empty((atoms.shape[0], 7, 7))
        block[:, :6, :6] = moment
        block[:, :6, 6] = m
        block[:, 6, :6] = m
        block[:, 6, 6] = 1.0
        g7 = np.linalg.det(block)
        out_rho.append(rho)
        out_g7.append(g7)
    return {
        "min_eig": min_eig,
        "det_m": det_m,
        "rho": np.stack(out_rho, axis=1),
        "det_g7": np.stack(out_g7, axis=1),
        "identity_gap": np.stack(out_g7, axis=1) - det_m[:, None] * np.stack(out_rho, axis=1),
    }


def haar_frames(n: int, rng: np.random.Generator) -> tuple[np.ndarray, np.ndarray]:
    atoms = np.empty((n, 6, 3))
    weights = np.empty((n, 6))
    for i in range(n):
        q, _ = np.linalg.qr(rng.normal(size=(6, 3)))
        w = rng.random(6) + 0.02
        w = w / w.sum()
        weights[i] = w
        atoms[i] = q / np.sqrt(w)[:, None]
    return atoms, weights


def perturb_family(base_atoms: np.ndarray, base_weights: np.ndarray, n: int, rng, scales) -> tuple[np.ndarray, np.ndarray]:
    per = max(n // len(scales), 1)
    atoms_out = []
    weights_out = []
    for scale in scales:
        for _ in range(per):
            raw = base_atoms + scale * rng.normal(size=base_atoms.shape)
            w = np.clip(base_weights + scale * rng.normal(size=6), 1e-4, None)
            w = w / w.sum()
            whitened = ev.whiten(raw, w)
            if whitened is None:
                continue
            atoms_out.append(whitened)
            weights_out.append(w)
    if not atoms_out:
        return np.zeros((0, 6, 3)), np.zeros((0, 6))
    return np.stack(atoms_out), np.stack(weights_out)


def summarize_real(name: str, atoms: np.ndarray, probes: np.ndarray) -> dict:
    if atoms.shape[0] == 0:
        return {"name": name, "n": 0}
    schur = schur_batch(atoms, probes)
    min_eig = schur["min_eig"]
    stable = min_eig > 1e-4
    marginal = (min_eig > 1e-8) & ~stable
    singular = ~((stable) | (marginal))
    rho = schur["rho"]
    g7 = schur["det_g7"]
    max_rel = np.zeros(atoms.shape[0])
    max_def = np.zeros(atoms.shape[0])
    max_ratio = np.zeros(atoms.shape[0])
    for labels in TUPLES:
        s, a, b, c, d = labels
        rel, defect = heron_batch(atoms, labels)
        # Rebuild the three squared lengths so the degree-4 defect can be scaled.
        b_sab = _bracket_batch(atoms, s, a, b)
        b_scd = _bracket_batch(atoms, s, c, d)
        b_sac = _bracket_batch(atoms, s, a, c)
        b_sbd = _bracket_batch(atoms, s, b, d)
        b_sad = _bracket_batch(atoms, s, a, d)
        b_sbc = _bracket_batch(atoms, s, b, c)
        nx = np.abs(b_sab * b_scd) ** 2
        ny = np.abs(b_sac * b_sbd) ** 2
        nz = np.abs(b_sad * b_sbc) ** 2
        scale = np.maximum((nx + ny + nz) ** 2, 1.0)
        max_rel = np.maximum(max_rel, np.abs(rel))
        max_def = np.maximum(max_def, np.abs(defect))
        max_ratio = np.maximum(max_ratio, np.abs(defect) / scale)
    # One probe is the board probe v = (1,1,0)/sqrt(2), stored first.
    rho0 = rho[:, 0]
    g70 = g7[:, 0]
    rho_fail = stable & (np.abs(rho).max(axis=1) > 1e-6)
    heron_fail = max_def > 1e-4
    rel_fail = max_rel > 1e-6
    return {
        "name": name,
        "n": int(atoms.shape[0]),
        "n_stable": int(stable.sum()),
        "n_marginal": int(marginal.sum()),
        "n_singular": int(singular.sum()),
        "rho_max_abs_stable": float(np.abs(rho[stable]).max()) if stable.any() else None,
        "rho_max_abs_marginal": float(np.abs(rho[marginal]).max()) if marginal.any() else None,
        "det_g7_max_abs_stable": float(np.abs(g7[stable]).max()) if stable.any() else None,
        "det_g7_max_abs_all": float(np.abs(g7).max()),
        "det_g7_max_abs_singular": float(np.abs(g7[singular]).max()) if singular.any() else None,
        "rho_max_abs_singular": float(np.abs(rho[singular]).max()) if singular.any() else None,
        "rho0_max_abs_stable": float(np.abs(rho0[stable]).max()) if stable.any() else None,
        "g7_0_max_abs_stable": float(np.abs(g70[stable]).max()) if stable.any() else None,
        "identity_gap_max": float(np.max(np.abs(schur["identity_gap"][stable]))) if stable.any() else None,
        "n_rho_fail_stable": int(rho_fail.sum()),
        "heron_defect_max": float(max_def.max()),
        "heron_relative_max": float(max_ratio.max()),
        "gp_relation_max": float(max_rel.max()),
        "n_heron_fail_raw": int(heron_fail.sum()),
        "n_heron_fail_relative": int(np.sum(max_ratio > 1e-8)),
        "n_gp_fail": int(rel_fail.sum()),
        "det_m_min_stable": float(np.min(np.abs(schur["det_m"][stable]))) if stable.any() else None,
    }


def exact_gates() -> dict:
    import sys
    from pathlib import Path

    extra = Path("/tmp/gtz_py")
    if extra.is_dir() and str(extra) not in sys.path:
        sys.path.insert(0, str(extra))
    import sympy as sp

    def inner(a, b):
        return sp.expand(sum(sp.conjugate(a[k]) * b[k] for k in range(3)))

    def nrm2(v):
        return sp.simplify(sp.re(v) ** 2 + sp.im(v) ** 2)

    def leverage(a):
        return sp.simplify(sp.re(inner(a, a)))

    omega = -sp.Rational(1, 2) + sp.I * sp.sqrt(3) / 2
    s2 = sp.sqrt(2)
    trine = []
    for j in range(3):
        trine.append(sp.Matrix([s2, 0, sp.expand(omega**j)]))
    for j in range(3):
        trine.append(sp.Matrix([0, s2, sp.expand(omega**j)]))

    def hadamard(atoms):
        levs = [leverage(g) for g in atoms]
        n = len(atoms)
        M = sp.zeros(n)
        for i in range(n):
            for j in range(i, n):
                mij = sp.simplify(nrm2(inner(atoms[i], atoms[j])) / (levs[i] * levs[j]))
                M[i, j] = mij
                M[j, i] = mij
        return M, levs

    def rho_and_g7(M, atoms, probe):
        levs = [leverage(g) for g in atoms]
        plev = leverage(probe)
        m = sp.zeros(len(atoms), 1)
        for i in range(len(atoms)):
            m[i, 0] = sp.simplify(nrm2(inner(atoms[i], probe)) / (levs[i] * plev))
        det_m = sp.factor(sp.simplify(M.det()))
        solved = M.LUsolve(m)
        quad = sp.simplify((m.T * solved)[0])
        rho = sp.simplify(1 - quad)
        G = sp.zeros(7)
        G[:6, :6] = M
        G[:6, 6] = m
        G[6, :6] = m.T
        G[6, 6] = 1
        det_g = sp.factor(sp.simplify(G.det()))
        return det_m, rho, det_g, m

    def heron(atoms, labels):
        def bracket(i, j, k):
            return sp.expand(sp.Matrix.hstack(atoms[i], atoms[j], atoms[k]).det())

        s, a, b, c, d = labels
        x = sp.expand(bracket(s, a, b) * bracket(s, c, d))
        y = sp.expand(bracket(s, a, c) * bracket(s, b, d))
        z = sp.expand(bracket(s, a, d) * bracket(s, b, c))
        rel = sp.simplify(x - y + z)
        nx, ny, nz = nrm2(x), nrm2(y), nrm2(z)
        defect = sp.factor(sp.simplify(4 * (nx * ny + ny * nz + nz * nx) - (nx + ny + nz) ** 2))
        return rel, defect, nx, ny, nz

    def tie_leg(atoms, triple):
        gs = [atoms[i] for i in triple]
        lev = [leverage(g) for g in gs]
        beta = [[inner(gs[a], gs[b]) for b in range(3)] for a in range(3)]
        exc = [lev[i] - 1 for i in range(3)]
        minor = 0
        for a, b in ((0, 1), (0, 2), (1, 2)):
            minor += exc[a] * exc[b] - sp.simplify(beta[a][b] * beta[b][a])
        tee = sp.expand(beta[0][1] * beta[1][2] * beta[2][0])
        gram = sp.eye(3)
        for a in range(3):
            for b in range(3):
                gram[a, b] = beta[a][b] - (1 if a == b else 0)
        det = sp.simplify(sp.expand(gram.det()))
        mod = sp.simplify(nrm2(beta[0][1]) * nrm2(beta[1][2]) * nrm2(beta[2][0]))
        return {
            "minor_sum": str(sp.simplify(minor)),
            "discriminant_tie": str(det),
            "re_T": str(sp.simplify(sp.re(tee))),
            "abs_T_sq": str(sp.simplify(nrm2(tee))),
            "mod_prod": str(mod),
            "phase_defect": str(sp.simplify(nrm2(tee) - sp.re(tee) ** 2)),
        }

    def fourth(M, share):
        total = 0
        for i in range(6):
            for j in range(6):
                total += share * share * M[i, j] ** 2
        return sp.simplify(total)

    probe = sp.Matrix([1, 1, 0]) / sp.sqrt(2)
    M_t, levs_t = hadamard(trine)
    det_m, rho, det_g, mcol = rho_and_g7(M_t, trine, probe)
    shares = sp.Matrix([sp.Rational(1, 2)] * 6)
    ms = sp.simplify(M_t * shares)
    rel, defect, nx, ny, nz = heron(trine, (3, 0, 1, 2, 4))
    rel_deg, defect_deg, _, _, _ = heron(trine, (0, 1, 2, 3, 4))
    # Count nondegenerate ordered 5-tuples: defect != 0.
    # 6*5*4*3*2 = 720 is too many for exact expand. Sample the board claim
    # by scanning a structured set and one full permutation class of a seed.
    nonzero = 0
    scanned = 0
    seed_pools = [
        (3, 0, 1, 2, 4),
        (4, 0, 1, 2, 5),
        (5, 0, 1, 2, 3),
        (3, 1, 2, 0, 4),
        (4, 1, 0, 2, 5),
        (5, 2, 0, 1, 3),
        (3, 0, 2, 1, 5),
        (4, 0, 2, 1, 3),
        (5, 1, 0, 2, 4),
        (3, 2, 0, 1, 4),
        (4, 2, 1, 0, 5),
        (5, 0, 2, 1, 4),
    ]
    defects_seen = []
    for labels in seed_pools:
        scanned += 1
        _, dft, *_ = heron(trine, labels)
        defects_seen.append(str(dft))
        if sp.simplify(dft) != 0:
            nonzero += 1

    # Icosahedron, exact, leverage 3.
    radius = 3 * sp.sqrt(5) / 5
    short = sp.sqrt((3 - radius) / 2)
    long = sp.sqrt((3 + radius) / 2)
    ico = [
        sp.Matrix([short, long, 0]),
        sp.Matrix([-short, long, 0]),
        sp.Matrix([0, short, long]),
        sp.Matrix([0, -short, long]),
        sp.Matrix([long, 0, short]),
        sp.Matrix([long, 0, -short]),
    ]
    M_i, _ = hadamard(ico)
    det_mi, rho_i, det_gi, _ = rho_and_g7(M_i, ico, probe)
    rel_i, def_i, _, _, _ = heron(ico, (0, 1, 2, 3, 4))
    mom_t = fourth(M_t, sp.Rational(1, 2))
    mom_i = fourth(M_i, sp.Rational(1, 2))

    return {
        "trine_det_M": str(det_m),
        "trine_rho": str(rho),
        "trine_det_G7": str(det_g),
        "trine_m_entries": [str(sp.simplify(mcol[i, 0])) for i in range(6)],
        "trine_Ms_minus_one": [str(sp.simplify(ms[i] - 1)) for i in range(6)],
        "trine_leverages": [str(v) for v in levs_t],
        "trine_heron_30124": {
            "relation": str(rel),
            "defect": str(defect),
            "lengths": [str(nx), str(ny), str(nz)],
        },
        "trine_heron_01234": {"relation": str(rel_deg), "defect": str(defect_deg)},
        "trine_tie_013": tie_leg(trine, (0, 1, 3)),
        "trine_fourth_moment": str(mom_t),
        "trine_nonzero_defects_in_seed": nonzero,
        "trine_seed_scanned": scanned,
        "trine_seed_defects": defects_seen,
        "icosa_det_M": str(det_mi),
        "icosa_rho": str(rho_i),
        "icosa_det_G7": str(det_gi),
        "icosa_heron_01234": {"relation": str(rel_i), "defect": str(def_i)},
        "icosa_fourth_moment": str(mom_i),
        "icosa_M_equals_pattern": str(sp.simplify(M_i - (sp.Rational(4, 5) * sp.eye(6) + sp.Rational(1, 5) * sp.ones(6)))),
    }


def rotation_probe() -> dict:
    """Apply the LPI-500 product R_3 in SO(3, Z[1/25]) to two real frames."""
    c = Fraction(3, 5)
    s = Fraction(4, 5)

    def givens(i, j, cc, ss):
        M = [[Fraction(1 if r == col else 0) for col in range(3)] for r in range(3)]
        M[i][i] = cc
        M[i][j] = -ss
        M[j][i] = ss
        M[j][j] = cc
        return M

    def matmul(A, B):
        return [[sum(A[r][k] * B[k][col] for k in range(3)) for col in range(3)] for r in range(3)]

    R = matmul(givens(0, 1, c, s), givens(1, 2, c, s))
    gram = matmul([[R[k][i] for k in range(3)] for i in range(3)], R)
    exact_I = gram == [[Fraction(1 if i == j else 0) for j in range(3)] for i in range(3)]
    Rf = np.array([[float(x) for x in row] for row in R])
    float_resid = float(np.linalg.norm(Rf.T @ Rf - np.eye(3)))
    out = {
        "R_rows": [[str(x) for x in row] for row in R],
        "exact_RTR_eq_I": bool(exact_I),
        "float64_orth_residual": float_resid,
        "frames": {},
    }
    probes = PROBE_SET
    for name, design in (
        ("icosa", ev.icosa_design()),
        ("split_tetra", ev.split_tetra()),
        ("coordinate_diagonal", ev.coordinate_diagonal_design()),
    ):
        atoms, weights = design
        rotated = atoms @ Rf.T
        phi0 = ev.domination_value(atoms)
        phi1 = ev.domination_value(rotated)
        s0 = schur_batch(atoms[None, :, :], probes)
        s1 = schur_batch(rotated[None, :, :], probes)
        rel0, def0 = heron_batch(atoms[None, :, :], (0, 1, 2, 3, 4))
        rel1, def1 = heron_batch(rotated[None, :, :], (0, 1, 2, 3, 4))
        def finite(value):
            value = float(value)
            return value if np.isfinite(value) else None

        out["frames"][name] = {
            "phi_before": phi0,
            "phi_after": phi1,
            "phi_drift": abs(phi1 - phi0),
            "rho_before": [finite(s0["rho"][0, i]) for i in range(probes.shape[0])],
            "rho_after": [finite(s1["rho"][0, i]) for i in range(probes.shape[0])],
            "det_g7_before": [finite(s0["det_g7"][0, i]) for i in range(probes.shape[0])],
            "det_g7_after": [finite(s1["det_g7"][0, i]) for i in range(probes.shape[0])],
            "probe_names": PROBE_NAMES,
            "min_eig_before": float(s0["min_eig"][0]),
            "min_eig_after": float(s1["min_eig"][0]),
            "heron_before": float(def0[0]),
            "heron_after": float(def1[0]),
            "gp_before": float(rel0[0]),
            "gp_after": float(rel1[0]),
        }
    return out


def complex_float_check() -> dict:
    """Float cross-check. Exact values come from exact_gates."""
    trine, w = ev.trine_design()
    # Real Schur formula does not apply directly. Build M from complex atoms.
    lev = np.linalg.norm(trine, axis=1)
    units = trine / lev[:, None]
    gram = np.empty((6, 6), dtype=np.complex128)
    for i in range(6):
        for j in range(6):
            gram[i, j] = np.vdot(units[i], units[j])
    M = np.abs(gram) ** 2
    def frame_probe(units_f, moment, v):
        mv = np.array([abs(np.vdot(units_f[i], np.asarray(v, dtype=np.complex128))) ** 2 for i in range(6)])
        coef = np.linalg.pinv(moment, rcond=1e-12) @ mv
        block = np.zeros((7, 7))
        block[:6, :6] = moment.real if np.allclose(moment.imag, 0) else moment.real
        # Overlap Gram is real by construction (|⟨u_i,u_j⟩|^2).
        block[:6, :6] = np.real(moment)
        block[:6, 6] = mv
        block[6, :6] = mv
        block[6, 6] = 1.0
        return float(1.0 - mv @ coef), float(np.linalg.det(block))

    v = PROBE.astype(np.complex128)
    rho, det_g7_trine = frame_probe(units, M, v)
    trine_probes = {
        "v110": PROBE,
        "e1": PROBE_E1,
        "v101": PROBE_V101,
        "v011": PROBE_V011,
        "v111": PROBE_V111,
        "e3": PROBE_E3,
        "real_killer": np.array([np.sqrt(2.0 / 3.0), 0.0, 1.0 / np.sqrt(3.0)]),
    }
    trine_catalog = {}
    for name, vec in trine_probes.items():
        rv, gv = frame_probe(units, M, vec)
        trine_catalog[name] = {"rho": rv, "det_g7": gv}
    # Heron on the complex trine, tuple (3,0,1,2,4).
    def br(i, j, k):
        return np.linalg.det(np.stack([trine[i], trine[j], trine[k]], axis=1))

    s, a, b, c, d = (3, 0, 1, 2, 4)
    x = br(s, a, b) * br(s, c, d)
    y = br(s, a, c) * br(s, b, d)
    z = br(s, a, d) * br(s, b, c)
    nx, ny, nz = abs(x) ** 2, abs(y) ** 2, abs(z) ** 2
    defect = 4 * (nx * ny + ny * nz + nz * nx) - (nx + ny + nz) ** 2
    padded, pw = ev.padded_sic_design()
    lev_p = np.linalg.norm(padded, axis=1)
    up = padded / lev_p[:, None]
    gp = np.empty((6, 6), dtype=np.complex128)
    for i in range(6):
        for j in range(6):
            gp[i, j] = np.vdot(up[i], up[j])
    Mp = np.abs(gp) ** 2
    mp_ = np.array([abs(np.vdot(up[i], v)) ** 2 for i in range(6)])
    eigs_p = np.linalg.eigvalsh(Mp)

    padded_catalog = {}
    for name, vec in trine_probes.items():
        rv, gv = frame_probe(up, Mp, vec)
        padded_catalog[name] = {"rho": rv, "det_g7": gv}

    return {
        "trine_rho_float": rho,
        "trine_det_M_float": float(np.linalg.det(M)),
        "trine_det_G7_float": det_g7_trine,
        "trine_catalog": trine_catalog,
        "padded_catalog": padded_catalog,
        "trine_heron_float": float(defect.real),
        "trine_gp_float": complex(x - y + z),
        "padded_min_eig": float(eigs_p[0]),
        "padded_rank": int(np.sum(eigs_p > 1e-8)),
        "padded_rho_v110": padded_catalog["v110"]["rho"],
        "padded_rho_v101": padded_catalog["v101"]["rho"],
        "padded_rho_v011": padded_catalog["v011"]["rho"],
        "padded_rho_v111": padded_catalog["v111"]["rho"],
        "padded_det_M": float(np.linalg.det(Mp)),
        "phi_trine": ev.domination_value(trine),
        "chart_trine": ev.chart_of_design(trine, w),
        "phi_padded": ev.domination_value(padded),
        "chart_padded": ev.chart_of_design(padded, pw),
    }


def main() -> None:
    t0 = time.time()
    rng = np.random.default_rng(20260101)
    probes = PROBE_SET
    haar_a, _ = haar_frames(8000, rng)
    tetra_a, tetra_w = ev.split_tetra(0.08, 0.14)
    near_a, _ = perturb_family(tetra_a, tetra_w, 1500, rng, (1e-4, 1e-3, 1e-2, 3e-2, 0.1))
    ico_a, ico_w = ev.icosa_design()
    ico_n, _ = perturb_family(ico_a, ico_w, 600, rng, (1e-3, 1e-2, 5e-2))
    diag_a, diag_w = ev.coordinate_diagonal_design()
    diag_n, _ = perturb_family(diag_a, diag_w, 500, rng, (1e-3, 1e-2, 5e-2))
    # Window chart, factored, then perturbed.
    projection, w_win = ev.window_chart()
    rows = ev.factor_frame(projection)
    win_atoms = rows / np.sqrt(w_win)[:, None]
    win_n, _ = perturb_family(win_atoms, w_win, 400, rng, (1e-3, 1e-2, 5e-2))

    families = {
        "haar": summarize_real("haar", haar_a, probes),
        "near_split_tetra": summarize_real("near_split_tetra", near_a, probes),
        "near_icosa": summarize_real("near_icosa", ico_n, probes),
        "near_coordinate": summarize_real("near_coordinate", diag_n, probes),
        "near_window": summarize_real("near_window", win_n, probes),
    }
    named = {}
    for name, design in (
        ("icosa", ev.icosa_design()),
        ("coordinate_diagonal", ev.coordinate_diagonal_design()),
        ("split_tetra", ev.split_tetra()),
        ("uniform_tie_qsqrt5", ev.uniform_tie_qsqrt5()),
        ("split_tie_c", ev.split_tie_c()),
        ("split_tie_d", ev.split_tie_d()),
        ("repeated_basis", ev.repeated_basis_design()),
        ("window", (win_atoms, w_win)),
    ):
        atoms, _weights = design
        named[name] = summarize_real(name, atoms[None, :, :], probes)
        sch = schur_batch(atoms[None, :, :], probes)
        named[name]["probes"] = {
            PROBE_NAMES[i]: {
                "rho": float(sch["rho"][0, i]),
                "det_g7": float(sch["det_g7"][0, i]),
            }
            for i in range(len(PROBE_NAMES))
        }

    exact = exact_gates()
    rot = rotation_probe()
    cpx = complex_float_check()
    payload = {
        "seconds": time.time() - t0,
        "n_real_frames": int(sum(fam["n"] for fam in families.values())),
        "families": families,
        "named": named,
        "exact": exact,
        "rotation": rot,
        "complex_float": {
            "trine_rho_float": cpx["trine_rho_float"],
            "trine_det_M_float": cpx["trine_det_M_float"],
            "trine_det_G7_float": cpx["trine_det_G7_float"],
            "trine_heron_float": cpx["trine_heron_float"],
            "trine_gp_real": float(np.real(cpx["trine_gp_float"])),
            "trine_gp_imag": float(np.imag(cpx["trine_gp_float"])),
            "padded_min_eig": cpx["padded_min_eig"],
            "padded_rank": cpx["padded_rank"],
            "padded_rho_v110": cpx["padded_rho_v110"],
            "padded_rho_v101": cpx["padded_rho_v101"],
            "padded_rho_v011": cpx["padded_rho_v011"],
            "padded_rho_v111": cpx["padded_rho_v111"],
            "padded_det_M": cpx["padded_det_M"],
            "trine_catalog": cpx["trine_catalog"],
            "padded_catalog": cpx["padded_catalog"],
            "phi_trine": cpx["phi_trine"],
            "chart_trine": cpx["chart_trine"],
            "phi_padded": cpx["phi_padded"],
            "chart_padded": cpx["chart_padded"],
        },
        "levels": {
            "trine_chart": ev.TRINE_CHART,
            "trine_phi": ev.TRINE_PHI,
            "padded_chart": ev.PADDED_CHART,
            "padded_phi": ev.PADDED_PHI,
            "ico_value": (17.0 - 3.0 * np.sqrt(41.0)) / 60.0,
            "band_floor": -4.0 / 27.0,
            "fourth_floor": 9.0 / 5.0,
        },
    }
    path = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_gtz63_real_barrier_assault/adversarial/stress_gates.json"
    with open(path, "w") as fh:
        json.dump(payload, fh, indent=2)
    print(json.dumps({k: payload[k] for k in ("seconds", "n_real_frames", "families", "named", "exact", "complex_float", "levels")}, indent=2)[:20000])
    print("WROTE", path)


if __name__ == "__main__":
    main()
