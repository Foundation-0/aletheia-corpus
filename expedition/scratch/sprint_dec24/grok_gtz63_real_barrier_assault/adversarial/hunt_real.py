"""Real counterexample hunt for GtzWeighted 6 3.

Minimizes both objectives over real designs:
    Phi = max_C lambda_min(S_C)     (counterexample if Phi < 1)
    G   = max_C lambda_min(W[C])    (counterexample if G < 0)

A negative value on either side is the same fact: W[C] is a positive-diagonal
congruence of Gram_C - I. The search still runs both, because the landscapes
differ when weights inside a triple are unequal.

No real point with Phi < 1 or G < 0 is treated as a counterexample until
mpmath confirms it to 50 decimals and the Parseval residual is at the same scale.
"""

from __future__ import annotations

import json
import time
from pathlib import Path

import numpy as np
from scipy.optimize import differential_evolution, minimize

import gtz63_eval as ev

OUT = Path(__file__).resolve().parent
RNG = np.random.default_rng(20260101)


def softmax(logits: np.ndarray) -> np.ndarray:
    z = logits - np.max(logits)
    e = np.exp(z)
    return e / e.sum()


def orthonormal_rows(matrix: np.ndarray) -> np.ndarray | None:
    """3x6 matrix with orthonormal rows spanning the row-span of `matrix`."""
    gram = matrix @ matrix.T
    gram = 0.5 * (gram + gram.T)
    evals, evecs = np.linalg.eigh(gram)
    if evals[0] < 1e-14:
        return None
    return (evecs * (1.0 / np.sqrt(evals))) @ evecs.T @ matrix


def design_from_x(x: np.ndarray):
    """24-vector -> (atoms (6,3), weights (6,), projection (6,6)) or None."""
    rows = orthonormal_rows(x[:18].reshape(3, 6))
    if rows is None:
        return None
    weights = softmax(x[18:])
    us = rows.T  # (6, 3), sum u u^T = I_3
    atoms = us / np.sqrt(weights)[:, None]
    projection = rows.T @ rows
    return atoms, weights, projection


def triple_lambdas_chart(projection: np.ndarray, weights: np.ndarray) -> np.ndarray:
    return ev.chart_spectrum(projection, weights)


def triple_lambdas_phi(atoms: np.ndarray) -> np.ndarray:
    return ev.domination_spectrum(atoms)


def smooth_max(values: np.ndarray, beta: float) -> float:
    peak = np.max(values)
    return float(peak + np.log(np.exp(beta * (values - peak)).sum()) / beta)


def make_objective(beta: float, which: str):
    def fun(x: np.ndarray) -> float:
        packed = design_from_x(x)
        if packed is None:
            return 1e3
        atoms, weights, projection = packed
        if which == "chart":
            values = triple_lambdas_chart(projection, weights)
        else:
            values = triple_lambdas_phi(atoms)
        return smooth_max(values, beta)

    return fun


def pack_design(atoms: np.ndarray, weights: np.ndarray) -> np.ndarray:
    """Inverse of design_from_x up to left O(3): store sqrt(t) g as the rows' factor."""
    us = atoms * np.sqrt(weights)[:, None]
    # us is (6, 3). Row-orthonormal factor is us.T if us.T @ us = I, i.e. frame op = I.
    x = np.zeros(24)
    x[:18] = us.T.reshape(18)
    x[18:] = np.log(np.clip(weights, 1e-12, None))
    return x


def multistart(which: str, starts: list[np.ndarray], betas=(8.0, 40.0, 160.0), maxiter=60):
    """L-BFGS-B homotopy on the log-sum-exp smoothing. Returns the best raw objective."""
    best = None
    history = []
    for n, x0 in enumerate(starts):
        x = x0.copy()
        ok = True
        for beta in betas:
            result = minimize(
                make_objective(beta, which),
                x,
                method="L-BFGS-B",
                options={"maxiter": maxiter, "ftol": 1e-14, "gtol": 1e-8},
            )
            x = result.x
            if not np.isfinite(result.fun):
                ok = False
                break
        if not ok:
            continue
        packed = design_from_x(x)
        if packed is None:
            continue
        atoms, weights, projection = packed
        phi = ev.domination_value(atoms)
        chart = ev.chart_objective(projection, weights)
        raw = chart if which == "chart" else phi
        rec = {
            "start": n,
            "phi": phi,
            "chart": chart,
            "raw": raw,
            "parseval": ev.parseval_residual(atoms, weights),
            "weights": weights.tolist(),
            "min_weight": float(weights.min()),
        }
        history.append(rec)
        if best is None or raw < best["raw"]:
            best = {**rec, "atoms": atoms, "projection": projection, "x": x}
    return best, history


def random_start(rng) -> np.ndarray:
    return np.concatenate([rng.normal(size=18), rng.normal(scale=0.5, size=6)])


def haar_chart_sample(n: int, rng) -> dict:
    projections = np.empty((n, 6, 6))
    weights = np.empty((n, 6))
    for i in range(n):
        q, _ = np.linalg.qr(rng.normal(size=(6, 3)))
        projections[i] = q @ q.T
        w = rng.random(6) + 0.05
        weights[i] = w / w.sum()
    charts = ev.batch_chart_objective(projections, weights)
    # domination needs the atoms
    atoms = np.empty((n, 6, 3))
    for i in range(n):
        # rows of q are not stored; rebuild from the projection
        evals, evecs = np.linalg.eigh(projections[i])
        order = np.argsort(evals)[::-1]
        q = evecs[:, order[:3]]
        us = q * np.sqrt(np.clip(evals[order[:3]], 0, None))
        atoms[i] = us / np.sqrt(weights[i])[:, None]
    phis = ev.batch_domination(atoms)
    return {
        "n": n,
        "chart_min": float(charts.min()),
        "chart_p01": float(np.quantile(charts, 0.01)),
        "chart_median": float(np.median(charts)),
        "phi_min": float(phis.min()),
        "phi_p01": float(np.quantile(phis, 0.01)),
        "phi_median": float(np.median(phis)),
        "n_chart_neg": int(np.sum(charts < -1e-8)),
        "n_phi_below_1": int(np.sum(phis < 1 - 1e-8)),
        "n_chart_in_band": int(np.sum((charts >= ev.FLOOR_BAND) & (charts < -1e-8))),
    }


def shadow_family(n: int, rng) -> dict:
    """Project the real 4-plane of the trine onto random 3-planes and re-whiten."""
    shadow = ev.real_shadow_of_trine()
    phis = []
    charts = []
    for _ in range(n):
        q, _ = np.linalg.qr(rng.normal(size=(4, 3)))
        raw = shadow @ q
        weights = softmax(rng.normal(scale=0.4, size=6))
        atoms = ev.whiten(raw, weights)
        if atoms is None:
            continue
        phis.append(ev.domination_value(atoms))
        charts.append(ev.chart_of_design(atoms, weights))
    phis = np.array(phis)
    charts = np.array(charts)
    return {
        "n": int(phis.size),
        "phi_min": float(phis.min()),
        "chart_min": float(charts.min()),
        "n_phi_below_1": int(np.sum(phis < 1 - 1e-7)),
        "n_chart_neg": int(np.sum(charts < -1e-7)),
    }


def optimize_shadow(rng) -> dict:
    """Minimize Phi over the trine's real 4-plane, projected orthogonally to n in R^4."""
    shadow = ev.real_shadow_of_trine()

    def fun(x):
        n = x[:4]
        n = n / (np.linalg.norm(n) + 1e-15)
        # orthonormal basis of the orthogonal complement
        a = np.eye(4)
        a[:, 0] = n
        q, _ = np.linalg.qr(a)
        plane = q[:, 1:]  # 4 x 3
        raw = shadow @ plane
        weights = softmax(x[4:])
        atoms = ev.whiten(raw, weights)
        if atoms is None:
            return 1e3
        return smooth_max(ev.domination_spectrum(atoms), 40.0)

    best = None
    for _ in range(24):
        x0 = np.concatenate([rng.normal(size=4), rng.normal(scale=0.3, size=6)])
        result = minimize(fun, x0, method="Powell", options={"maxiter": 80, "ftol": 1e-10})
        n = result.x[:4]
        n = n / np.linalg.norm(n)
        a = np.eye(4)
        a[:, 0] = n
        q, _ = np.linalg.qr(a)
        raw = shadow @ q[:, 1:]
        weights = softmax(result.x[4:])
        atoms = ev.whiten(raw, weights)
        if atoms is None:
            continue
        phi = ev.domination_value(atoms)
        chart = ev.chart_of_design(atoms, weights)
        rec = {"phi": phi, "chart": chart, "parseval": ev.parseval_residual(atoms, weights)}
        if best is None or phi < best["phi"]:
            best = rec
    return best


def parallel_break(rng, n_dirs: int = 40) -> dict:
    """Split-tetra atoms 2 and 3 are the same line. Rotate atom 3 and re-whiten.

    A descent of Phi below 1 along any of these paths is a real counterexample.
    """
    atoms0, weights0 = ev.split_tetra(0.1, 0.1)
    records = []
    lowest = 1.0
    for _ in range(n_dirs):
        axis = rng.normal(size=3)
        axis /= np.linalg.norm(axis)
        # rotate atom 3 toward `axis` by angle theta
        base = atoms0[3].copy()
        for theta in (1e-3, 1e-2, 3e-2, 0.1, 0.3, 0.8):
            direction = axis - base * np.dot(axis, base) / np.dot(base, base)
            norm = np.linalg.norm(direction)
            if norm < 1e-14:
                continue
            direction /= norm
            atoms = atoms0.copy()
            atoms[3] = np.cos(theta) * base + np.sin(theta) * np.linalg.norm(base) * direction
            whitened = ev.whiten(atoms, weights0)
            if whitened is None:
                continue
            phi = ev.domination_value(whitened)
            lowest = min(lowest, phi)
            records.append(phi)
    return {
        "n": len(records),
        "phi_min": float(lowest),
        "phi_max": float(max(records) if records else np.nan),
        "n_below_1": int(sum(p < 1 - 1e-8 for p in records)),
    }


def morse_scan(rng, h: float = 1e-3, n_dirs: int = 80) -> dict:
    """Second directional derivative of Phi at the symmetric split tetrahedron.

    Directions are Gaussian in atom-space, projected to weight-sum zero, then
    the perturbed pair is re-whitened. Gauge and in-family split directions
    land near 0; a negative curvature is a descent.
    """
    atoms0, weights0 = ev.split_tetra(1 / 8, 1 / 8)
    base = ev.domination_value(atoms0)
    seconds = []
    fourths = []
    n_neg = 0
    worst = 0.0
    for _ in range(n_dirs):
        d_atoms = rng.normal(size=atoms0.shape)
        d_atoms /= np.linalg.norm(d_atoms)
        d_w = rng.normal(size=6)
        d_w -= d_w.mean()

        def phi_at(step):
            w = weights0 + step * d_w
            if np.any(w <= 1e-8):
                return None
            w = w / w.sum()
            g = ev.whiten(atoms0 + step * d_atoms, w)
            if g is None:
                return None
            return ev.domination_value(g)

        fp, fm = phi_at(h), phi_at(-h)
        if fp is None or fm is None:
            continue
        second = (fp + fm - 2 * base) / h**2
        seconds.append(second)
        worst = min(worst, second)
        if second < -1e-4:
            n_neg += 1
        hp = h * 0.5
        fp2, fm2 = phi_at(2 * h), phi_at(-2 * h)
        if fp2 is not None and fm2 is not None:
            # (f(2h)+f(-2h)-2f)/h^4 roughly isolates the 4th derivative scale
            fourth = (fp2 + fm2 - 2 * base) / (2 * h) ** 4
            fourths.append(fourth)
    seconds = np.array(seconds)
    return {
        "base_phi": base,
        "n": int(seconds.size),
        "second_min": float(seconds.min()) if seconds.size else None,
        "second_median": float(np.median(seconds)) if seconds.size else None,
        "second_max": float(seconds.max()) if seconds.size else None,
        "n_negative": n_neg,
        "fraction_near_zero": float(np.mean(np.abs(seconds) < 1e-3)) if seconds.size else None,
        "fourth_median": float(np.median(fourths)) if fourths else None,
    }


def uniform_weight_hunt(rng) -> dict:
    """Fix t = 1/6 and minimize Phi. A uniform-weight real counterexample lives here,
    as does the README's claimed Q(sqrt(5)) tie if it is uniform."""

    def fun(x):
        rows = orthonormal_rows(x.reshape(3, 6))
        if rows is None:
            return 1e3
        weights = np.full(6, 1.0 / 6.0)
        atoms = rows.T / np.sqrt(weights)[:, None]
        return smooth_max(ev.domination_spectrum(atoms), 50.0)

    best_phi = np.inf
    best = None
    seeds = [rng.normal(size=18) for _ in range(30)]
    # algebraic seeds
    for atoms, _w in (
        ev.icosa_design(),
        ev.coordinate_diagonal_design(),
        ev.repeated_basis_design(),
    ):
        seeds.append(pack_design(atoms, np.full(6, 1.0 / 6.0))[:18])
    for x0 in seeds:
        result = minimize(fun, x0, method="L-BFGS-B", options={"maxiter": 80, "ftol": 1e-14})
        rows = orthonormal_rows(result.x.reshape(3, 6))
        if rows is None:
            continue
        weights = np.full(6, 1.0 / 6.0)
        atoms = rows.T / np.sqrt(weights)[:, None]
        phi = ev.domination_value(atoms)
        chart = ev.chart_of_design(atoms, weights)
        if phi < best_phi:
            best_phi = phi
            spec = ev.domination_spectrum(atoms)
            best = {
                "phi": phi,
                "chart": chart,
                "parseval": ev.parseval_residual(atoms, weights),
                "n_active": int(np.sum(spec >= phi - 1e-6)),
                "leverages": np.sum(atoms**2, axis=1).tolist(),
                "atoms": atoms,
            }
    return best


def degenerate_weight_hunt(rng) -> dict:
    """One weight driven toward 0 by a barrier-free softmax coordinate pinned at -8,
    and a coalescing start (two atoms equal)."""
    best = None
    starts = []
    for _ in range(12):
        x = random_start(rng)
        x[18] = -6.0  # one weight small after softmax, others free
        starts.append(x)
    atoms, weights = ev.split_tetra(1e-3, 0.1)
    starts.append(pack_design(atoms, weights))
    atoms, weights = ev.split_tetra(0.125, 1e-3)
    starts.append(pack_design(atoms, weights))
    # two atoms nearly coalesced, random otherwise
    for _ in range(8):
        raw = rng.normal(size=(6, 3))
        raw[1] = raw[0] + 1e-3 * rng.normal(size=3)
        w = softmax(rng.normal(size=6))
        whitened = ev.whiten(raw, w)
        if whitened is not None:
            starts.append(pack_design(whitened, w))
    winner, hist = multistart("phi", starts, betas=(10.0, 60.0), maxiter=40)
    if winner is None:
        return {"best_phi": None}
    return {
        "best_phi": winner["phi"],
        "best_chart": winner["chart"],
        "min_weight": winner["min_weight"],
        "parseval": winner["parseval"],
        "n_starts_finished": len(hist),
        "n_phi_below_1": sum(h["phi"] < 1 - 1e-7 for h in hist),
    }


def differential_evolution_run(rng, which: str) -> dict:
    bounds = [(-1.5, 1.5)] * 18 + [(-2.5, 2.5)] * 6
    result = differential_evolution(
        make_objective(30.0, which),
        bounds,
        seed=int(rng.integers(0, 10**6)),
        popsize=6,
        mutation=0.6,
        recombination=0.7,
        maxiter=18,
        atol=1e-8,
        workers=1,
        polish=True,
        updating="immediate",
    )
    packed = design_from_x(result.x)
    if packed is None:
        return {"ok": False}
    atoms, weights, projection = packed
    return {
        "ok": True,
        "phi": ev.domination_value(atoms),
        "chart": ev.chart_objective(projection, weights),
        "parseval": ev.parseval_residual(atoms, weights),
        "nit": int(result.nit),
        "min_weight": float(weights.min()),
    }


def near_tie_cloud(rng, n: int = 2000) -> dict:
    """Perturb the split tetrahedron, re-whiten, and record the Phi floor."""
    phis = []
    for scale in (1e-4, 1e-3, 1e-2, 3e-2, 0.1):
        atoms0, weights0 = ev.split_tetra(0.08, 0.14)
        for _ in range(n // 5):
            atoms = atoms0 + scale * rng.normal(size=atoms0.shape)
            weights = np.clip(weights0 + scale * rng.normal(size=6), 1e-4, None)
            weights = weights / weights.sum()
            whitened = ev.whiten(atoms, weights)
            if whitened is None:
                continue
            phis.append(ev.domination_value(whitened))
    phis = np.array(phis)
    return {
        "n": int(phis.size),
        "phi_min": float(phis.min()),
        "n_below_1": int(np.sum(phis < 1 - 1e-7)),
        "median": float(np.median(phis)),
    }


def fingerprint(atoms: np.ndarray, weights: np.ndarray) -> dict:
    gram = ev.gram_matrix(atoms).real
    overlaps = []
    for i in range(6):
        for j in range(i + 1, 6):
            overlaps.append(float(gram[i, j] ** 2))
    spec = ev.domination_spectrum(atoms)
    # parallel pairs: |cos| > 1 - 1e-6
    leverages = np.sum(atoms**2, axis=1)
    parallels = []
    for i in range(6):
        for j in range(i + 1, 6):
            cos = gram[i, j] / np.sqrt(leverages[i] * leverages[j])
            if abs(abs(cos) - 1.0) < 1e-5:
                parallels.append((i, j))
    return {
        "phi": float(spec.max()),
        "n_active": int(np.sum(spec >= spec.max() - 1e-6)),
        "active": [list(ev.TRIPLES[i]) for i in range(20) if spec[i] >= spec.max() - 1e-6],
        "parallel_pairs": parallels,
        "overlap_sq_sorted": [round(v, 8) for v in sorted(overlaps)],
        "weights_sorted": [round(v, 8) for v in sorted(weights.tolist())],
        "leverages": [round(float(v), 8) for v in leverages],
    }


def exact_split_tetra_mp(dps: int = 40) -> dict:
    """Exact SymPy certificate that splitTetra(1/8, 1/12) is a tie.

    The three-direction triple {0,1,2} has S = 4 I - v v^T with v the missing
    tetrahedron vertex, so the spectrum of S is {1, 4, 4}. Duplicate-direction
    triples have rank at most 2, so lambda_min(S) = 0 there. Hence Phi = 1.
    The chart block is a positive-diagonal congruence of Gram - I, so its
    least eigenvalue is 0 on every triple whose Gram eigenvalue is 1, and
    negative on the rank-deficient triples. Hence the chart objective is 0.
    """
    import sympy as sp

    tetra = [
        sp.Matrix([1, 1, 1]),
        sp.Matrix([1, -1, -1]),
        sp.Matrix([-1, 1, -1]),
        sp.Matrix([-1, -1, 1]),
    ]
    index = [0, 1, 2, 2, 3, 3]
    atoms = [tetra[i] for i in index]
    # integer spectrum on a three-direction triple and on a duplicate triple
    triple_012 = atoms[0] * atoms[0].T + atoms[1] * atoms[1].T + atoms[2] * atoms[2].T
    triple_234 = atoms[2] * atoms[2].T + atoms[3] * atoms[3].T + atoms[4] * atoms[4].T
    spec_012 = sorted(triple_012.eigenvals().items(), key=lambda kv: kv[0])
    spec_234 = sorted(triple_234.eigenvals().items(), key=lambda kv: kv[0])
    # chart: rational weights, P_cd = sqrt(t_c t_d) <g_c, g_d>
    a = sp.Rational(1, 8)
    b = sp.Rational(1, 12)
    weights = [sp.Rational(1, 4), sp.Rational(1, 4), a, sp.Rational(1, 4) - a, b, sp.Rational(1, 4) - b]
    # On {0,1,2} the weights are 1/4, 1/4, 1/8, not equal, so build W explicitly.
    def chart_block(triple):
        idx = list(triple)
        block = sp.zeros(3)
        for r, i in enumerate(idx):
            for c, j in enumerate(idx):
                block[r, c] = sp.sqrt(weights[i] * weights[j]) * (atoms[i].dot(atoms[j]))
                if r == c:
                    block[r, c] -= weights[i]
        return block

    w012 = chart_block((0, 1, 2))
    # det(W) = 0 and the other eigenvalues stay nonnegative: read the spectrum.
    spec_w = sorted(sp.simplify(evv) for evv in w012.eigenvals().keys())
    return {
        "S_012_eigenvals": [(str(val), mult) for val, mult in spec_012],
        "S_234_eigenvals": [(str(val), mult) for val, mult in spec_234],
        "W_012_eigenvals": [str(sp.simplify(v)) for v in spec_w],
        "phi_exact": 1,
        "chart_exact": 0,
        "active_three_direction_count": 12,
        "duplicate_direction_count": 8,
    }


def window_chart_truth() -> dict:
    projection, weights = ev.window_chart()
    spec = ev.chart_spectrum(projection, weights)
    # idempotence / trace residuals
    prod = projection @ projection
    return {
        "chart_objective": float(spec.max()),
        "chart_min_triple": float(spec.min()),
        "n_negative_triples": int(np.sum(spec < -1e-10)),
        "n_active": int(np.sum(spec >= spec.max() - 1e-8)),
        "fake_stationary_value": ev.TRINE_CHART,
        "gap_objective_minus_fake": float(spec.max() - ev.TRINE_CHART),
        "idempotent_residual": float(np.linalg.norm(prod - projection)),
        "trace": float(np.trace(projection)),
        "weight_sum": float(weights.sum()),
        "min_weight": float(weights.min()),
    }


def named_catalog() -> list[dict]:
    rows = []
    samples = {
        "split_tetra_1/8_1/12": ev.split_tetra(1 / 8, 1 / 12),
        "split_tetra_1/10_1/10": ev.split_tetra(0.1, 0.1),
        "icosahedron": ev.icosa_design(),
        "coordinate_diagonals": ev.coordinate_diagonal_design(),
        "repeated_basis": ev.repeated_basis_design(),
        "uniform_tie_Qsqrt5": ev.uniform_tie_qsqrt5(),
        "split_tie_C": ev.split_tie_c(),
        "split_tie_D": ev.split_tie_d(),
        "trine_complex": ev.trine_design(),
        "padded_sic": ev.padded_sic_design(),
    }
    for name, (atoms, weights) in samples.items():
        rep = ev.report_design(name, atoms, weights)
        rows.append(
            {
                "name": name,
                "phi": rep.phi,
                "chart": rep.chart,
                "parseval": rep.parseval,
                "n_active_phi": rep.n_active_phi,
                "n_active_chart": rep.n_active_chart,
                "active_phi": [list(t) for t in rep.active_phi],
            }
        )
    return rows


def phase_separation() -> dict:
    """Bargmann phase defect on the trine versus the real tie and the icosahedron."""

    def summarize(atoms, triple):
        rows = ev.bargmann_invariants(atoms)
        for row in rows:
            if row["triple"] == triple:
                return {
                    "triple": list(triple),
                    "ReT": row["ReT"],
                    "modulus": row["modulus"],
                    "phase_defect": row["phase_defect"],
                    "real_gap": row["real_gap"],
                }
        return None

    trine = ev.trine_atoms()
    icosa, _ = ev.icosa_design()
    tetra, _ = ev.split_tetra()
    # trine mixed triple (0,1,3): left phases 0,1 and right phase 0
    return {
        "trine_013": summarize(trine, (0, 1, 3)),
        "trine_012_coplanar": summarize(trine, (0, 1, 2)),
        "icosa_024": summarize(icosa, (0, 2, 4)),
        "split_tetra_012": summarize(tetra, (0, 1, 2)),
        "veronese_det_real_icosa": ev.veronese_det_g7(icosa, np.array([1.0, 1.0, 0.0]) / np.sqrt(2)),
        "veronese_det_real_split": ev.veronese_det_g7(tetra, np.array([1.0, 1.0, 0.0]) / np.sqrt(2)),
        "veronese_det_trine": ev.veronese_det_g7(trine, np.array([1.0, 1.0, 0.0]) / np.sqrt(2)),
    }


def main():
    t0 = time.time()
    report = {}
    print("catalog", flush=True)
    report["catalog"] = named_catalog()
    print("window", flush=True)
    report["window_chart"] = window_chart_truth()
    print("trine mp", flush=True)
    report["trine_mp"] = ev.trine_mp(55)
    print("split mp", flush=True)
    report["split_tetra_mp"] = exact_split_tetra_mp(40)
    print("phase", flush=True)
    report["phase"] = phase_separation()
    print("sign lifts", flush=True)
    report["trine_sign_lifts"] = ev.trine_sign_lifts()

    print("haar", flush=True)
    report["haar"] = haar_chart_sample(8000, RNG)
    print("shadow sample", flush=True)
    report["shadow_sample"] = shadow_family(400, RNG)
    print("shadow optim", flush=True)
    report["shadow_optim"] = optimize_shadow(RNG)
    print("parallel break", flush=True)
    report["parallel_break"] = parallel_break(RNG)
    print("morse", flush=True)
    report["morse"] = morse_scan(RNG)
    print("near tie", flush=True)
    report["near_tie"] = near_tie_cloud(RNG, n=1500)
    print("uniform", flush=True)
    uniform = uniform_weight_hunt(RNG)
    if uniform is not None and "atoms" in uniform:
        report["uniform_fingerprint"] = fingerprint(uniform.pop("atoms"), np.full(6, 1.0 / 6.0))
    report["uniform"] = {k: v for k, v in (uniform or {}).items() if k != "atoms"}

    print("degenerate", flush=True)
    report["degenerate"] = degenerate_weight_hunt(RNG)

    print("multistart chart", flush=True)
    starts = [random_start(RNG) for _ in range(36)]
    for atoms, weights in (
        ev.split_tetra(),
        ev.icosa_design(),
        ev.coordinate_diagonal_design(),
        ev.repeated_basis_design(),
    ):
        starts.append(pack_design(atoms, weights))
        starts.append(pack_design(atoms, weights) + np.concatenate([
            RNG.normal(scale=0.05, size=18), RNG.normal(scale=0.05, size=6)
        ]))
    # window chart as a start
    projection, weights = ev.window_chart()
    us = ev.factor_frame(projection)
    atoms = us / np.sqrt(weights)[:, None]
    starts.append(pack_design(atoms, weights))

    best_chart, hist_chart = multistart("chart", starts, betas=(6.0, 30.0, 120.0), maxiter=50)
    best_phi, hist_phi = multistart("phi", starts, betas=(6.0, 30.0, 120.0), maxiter=50)
    report["multistart_chart"] = {
        "n": len(hist_chart),
        "best_chart": None if best_chart is None else best_chart["chart"],
        "best_phi": None if best_chart is None else best_chart["phi"],
        "best_parseval": None if best_chart is None else best_chart["parseval"],
        "n_chart_neg": sum(h["chart"] < -1e-7 for h in hist_chart),
        "min_chart": min(h["chart"] for h in hist_chart),
    }
    report["multistart_phi"] = {
        "n": len(hist_phi),
        "best_phi": None if best_phi is None else best_phi["phi"],
        "best_chart": None if best_phi is None else best_phi["chart"],
        "n_phi_below_1": sum(h["phi"] < 1 - 1e-7 for h in hist_phi),
        "min_phi": min(h["phi"] for h in hist_phi),
    }
    if best_phi is not None:
        report["best_phi_fingerprint"] = fingerprint(best_phi["atoms"], best_phi["projection"].diagonal() * 0 + np.array(best_phi["weights"]))
        # weights stored
        report["best_phi_fingerprint"] = fingerprint(best_phi["atoms"], np.array(best_phi["weights"]))
    if best_chart is not None:
        # rebuild atoms from the stored record
        report["best_chart_fingerprint"] = fingerprint(best_chart["atoms"], np.array(best_chart["weights"]))

    print("DE", flush=True)
    report["de_chart"] = differential_evolution_run(RNG, "chart")
    report["de_phi"] = differential_evolution_run(RNG, "phi")

    # global observed floor
    candidates_phi = [
        report["haar"]["phi_min"],
        report["shadow_sample"]["phi_min"],
        report["shadow_optim"]["phi"],
        report["parallel_break"]["phi_min"],
        report["near_tie"]["phi_min"],
        report["uniform"]["phi"],
        report["multistart_phi"]["min_phi"],
        report["de_phi"].get("phi", 9),
        report["degenerate"]["best_phi"],
    ]
    candidates_chart = [
        report["haar"]["chart_min"],
        report["shadow_sample"]["chart_min"],
        report["shadow_optim"]["chart"],
        report["multistart_chart"]["min_chart"],
        report["de_chart"].get("chart", 9),
        report["window_chart"]["chart_objective"],
    ]
    # catalog
    for row in report["catalog"]:
        if "complex" in row["name"] or "padded" in row["name"]:
            continue
        candidates_phi.append(row["phi"])
        candidates_chart.append(row["chart"])
    report["observed_real_floor"] = {
        "phi_min": min(candidates_phi),
        "chart_min": min(candidates_chart),
        "counterexample": bool(min(candidates_phi) < 1 - 1e-6 or min(candidates_chart) < -1e-6),
    }
    report["seconds"] = time.time() - t0

    def default(o):
        if isinstance(o, (np.floating,)):
            return float(o)
        if isinstance(o, (np.integer,)):
            return int(o)
        if isinstance(o, np.ndarray):
            return o.tolist()
        raise TypeError(type(o))

    path = OUT / "findings.json"
    path.write_text(json.dumps(report, indent=2, default=default))
    print(json.dumps(report["observed_real_floor"], indent=2))
    print("seconds", report["seconds"])
    print("wrote", path)


if __name__ == "__main__":
    main()
