#!/usr/bin/env python3
"""Independent checks of the Plücker-weight shortcut and the Bargmann pigeonhole.

Plücker weight of a triple is det(S_C) = det[g_i, g_j, g_k]^2.
The weighted average is sum det(S_C) λ_min(S_C) / sum det(S_C).
Slack is that average minus 1.

The Bargmann sign of a triple is the sign of β_ab β_bc β_ca.
"""

from __future__ import annotations

import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
EXTRA = Path("/tmp/gtz_py")
if EXTRA.is_dir() and str(EXTRA) not in sys.path:
    sys.path.insert(0, str(EXTRA))

import gtz63_eval as ev

TRIPLES = list(itertools.combinations(range(6), 3))


def outer(v):
    # g g^*, conjugate on the second factor. Real frames are unchanged.
    return np.outer(v, np.conjugate(v))


def plucker_stats(atoms: np.ndarray) -> dict:
    atoms = np.asarray(atoms)
    num = 0.0
    den = 0.0
    phis = []
    n_pos = 0
    n_zero = 0
    for trip in TRIPLES:
        S = sum(outer(atoms[i]) for i in trip)
        S = 0.5 * (S + S.conj().T)
        evs = np.linalg.eigvalsh(S.real if not np.iscomplexobj(S) else S)
        lam = float(evs[0].real)
        # det(S) = product of eigenvalues. For a real frame this equals det(G)^2.
        gd = float(np.prod(evs).real)
        phis.append(lam)
        if gd > 1e-12:
            num += gd * lam
            den += gd
            n_pos += 1
        else:
            n_zero += 1
    phi = max(phis)
    avg = num / den if den > 0 else float("nan")
    return {
        "phi": phi,
        "avg": avg,
        "slack": avg - 1.0,
        "n_pos_det": n_pos,
        "n_zero_det": n_zero,
        "below_one": bool(avg < 1 - 1e-9 and phi >= 1 - 1e-8),
        "below_24_25": bool(avg < 24 / 25 and phi >= 1 - 1e-8),
    }


def bargmann_count(atoms: np.ndarray, tol: float = 1e-10) -> dict:
    g = np.asarray(atoms)
    gram = np.real(g @ np.conjugate(g).T) if np.iscomplexobj(g) else g @ g.T
    if np.iscomplexobj(g):
        # complex: use Re(T) > 0
        n_pos = 0
        n_zero = 0
        for a, b, c in TRIPLES:
            tee = gram[a, b] * gram[b, c] * gram[c, a]
            # gram above was real part only if I used .real. Recompute complex product.
        gram_c = np.empty((6, 6), dtype=np.complex128)
        for i in range(6):
            for j in range(6):
                gram_c[i, j] = np.vdot(g[i], g[j])
        n_pos = n_zero = n_neg = 0
        for a, b, c in TRIPLES:
            tee = gram_c[a, b] * gram_c[b, c] * gram_c[c, a]
            re = float(np.real(tee))
            if re > tol:
                n_pos += 1
            elif re < -tol:
                n_neg += 1
            else:
                n_zero += 1
        return {"n_pos": n_pos, "n_neg": n_neg, "n_zero": n_zero}
    n_pos = n_zero = n_neg = 0
    min_abs = np.inf
    for a, b, c in TRIPLES:
        tee = gram[a, b] * gram[b, c] * gram[c, a]
        min_abs = min(min_abs, abs(tee))
        if tee > tol:
            n_pos += 1
        elif tee < -tol:
            n_neg += 1
        else:
            n_zero += 1
    return {"n_pos": n_pos, "n_neg": n_neg, "n_zero": n_zero, "min_abs_T": float(min_abs)}


def neon_integer_frame():
    """Exact rational census of the uniform integer frame from the Neon drop."""
    cols = [
        (17, 17, 12),
        (17, -17, -12),
        (-17, -17, 12),
        (-17, 17, -12),
        (0, 0, 16),
        (0, 0, 18),
    ]
    # sum col col^T should be 1156 I
    acc = [[0] * 3 for _ in range(3)]
    for col in cols:
        for i in range(3):
            for j in range(3):
                acc[i][j] += col[i] * col[j]
    parseval_int = acc == [[1156 if i == j else 0 for j in range(3)] for i in range(3)]
    # S = (3/578) M, M = sum of col col^T over the triple.
    k = Fraction(3, 578)
    rows = []
    for trip in TRIPLES:
        M = [[0] * 3 for _ in range(3)]
        for idx in trip:
            col = cols[idx]
            for i in range(3):
                for j in range(3):
                    M[i][j] += col[i] * col[j]
        detM = (
            M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
        )
        detS = k**3 * detM
        # det(S - I) = det(k M - I)
        A = [[k * M[i][j] - (1 if i == j else 0) for j in range(3)] for i in range(3)]
        det_gap = (
            A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
            - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
            + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0])
        )
        rows.append({"trip": trip, "detS": detS, "det_gap": det_gap, "M": M})
    # Group by detS
    groups = {}
    for row in rows:
        key = str(row["detS"])
        groups.setdefault(key, []).append(row["trip"])
    return {
        "parseval_int": parseval_int,
        "n_zero_det": sum(1 for r in rows if r["detS"] == 0),
        "groups": {k: [list(t) for t in v] for k, v in groups.items()},
        "rows": rows,
    }


def cubic_min_eig_bounds(M, k: Fraction):
    """Rational enclosure of λ_min of k*M by bisection on the charpoly of the integer matrix.

    Eigenvalues of S = k M are k times eigenvalues of M. The charpoly of M is
    monic with integer coefficients. Sturm / sign changes via derivative-free
    bisection on det(M - t I), using exact Fraction.
    """
    def det_shift(t: Fraction) -> Fraction:
        A = [[M[i][j] - (t if i == j else 0) for j in range(3)] for i in range(3)]
        return (
            A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
            - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
            + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0])
        )

    # λ_min(M) lies in [0, trace]. Trace is positive.
    trace = M[0][0] + M[1][1] + M[2][2]
    lo, hi = Fraction(0), Fraction(trace)
    # If det(M) == 0, λ_min is 0.
    if det_shift(Fraction(0)) == 0:
        return Fraction(0), Fraction(0)
    # Find a bracket where det changes from the side below the smallest root.
    # At t < all eigenvalues, det(M - t I) = product(λ - t) > 0.
    # Just after λ_min, the product has one negative factor.
    for _ in range(80):
        mid = (lo + hi) / 2
        # count sign: we want the smallest t>0 with det <= 0, starting from det(0)>0
        if det_shift(mid) > 0:
            lo = mid
        else:
            hi = mid
    return k * lo, k * hi


def neon_eigen_enclosures(rows):
    k = Fraction(3, 578)
    out = []
    for row in rows:
        if row["detS"] == 0:
            out.append({"trip": list(row["trip"]), "lam": "0", "detS": "0"})
            continue
        lo, hi = cubic_min_eig_bounds(row["M"], k)
        out.append(
            {
                "trip": list(row["trip"]),
                "detS": str(row["detS"]),
                "det_gap": str(row["det_gap"]),
                "lam_lo": str(lo),
                "lam_hi": str(hi),
                "lam_lo_f": float(lo),
                "lam_hi_f": float(hi),
            }
        )
    return out


def neon_plucker_slack_bound(rows):
    """Upper-bound sum det(S)(λ - 1) / sum det(S) using the eigenvalue enclosures.

    For an upper bound on the slack, use λ_hi on every triple.
    """
    k = Fraction(3, 578)
    num_hi = Fraction(0)
    den = Fraction(0)
    num_lo = Fraction(0)
    for row in rows:
        if row["detS"] == 0:
            continue
        lo, hi = cubic_min_eig_bounds(row["M"], k)
        den += row["detS"]
        num_hi += row["detS"] * hi
        num_lo += row["detS"] * lo
    return {
        "slack_lo": str(num_lo / den - 1),
        "slack_hi": str(num_hi / den - 1),
        "slack_lo_f": float(num_lo / den - 1),
        "slack_hi_f": float(num_hi / den - 1),
        "avg_hi_f": float(num_hi / den),
        "den": str(den),
    }


def switching_census():
    """Gauge-fixed sign patterns of K_6. Edges from 0 are +. Free: C(5,2)=10."""
    free = [(i, j) for i in range(1, 6) for j in range(i + 1, 6)]
    assert len(free) == 10
    triples = TRIPLES
    fives = list(itertools.combinations(range(6), 5))
    hist = {}
    valid = 0
    forbidden = 0
    for mask in range(1 << 10):
        sign = {}
        for j in range(1, 6):
            sign[(0, j)] = 1
        for bit, edge in enumerate(free):
            sign[edge] = 1 if (mask >> bit) & 1 else -1

        def edge_sign(a, b):
            return sign[(a, b) if a < b else (b, a)]

        triple_sign = {}
        n_pos = 0
        for a, b, c in triples:
            s = edge_sign(a, b) * edge_sign(b, c) * edge_sign(c, a)
            triple_sign[(a, b, c)] = s
            if s > 0:
                n_pos += 1
        bad = False
        for subset in fives:
            sub_trips = [t for t in triples if all(v in subset for v in t)]
            if all(triple_sign[t] < 0 for t in sub_trips):
                bad = True
                break
        if bad:
            forbidden += 1
            continue
        valid += 1
        hist[n_pos] = hist.get(n_pos, 0) + 1
    return {
        "valid": valid,
        "forbidden": forbidden,
        "histogram": {str(k): hist[k] for k in sorted(hist)},
        "min_positive": min(hist) if hist else None,
    }


def exact_tie_slack():
    import sympy as sp

    def atoms_c():
        s3 = sp.sqrt(3)
        s15 = sp.sqrt(15)
        return [
            sp.Matrix([2, 0, s3 / 3]),
            sp.Matrix([0, 0, -s15 / 3]),
            sp.Matrix([1, s3, -s3 / 3]),
            sp.Matrix([0, 0, s15 / 3]),
            sp.Matrix([-1, s3, s3 / 3]),
            sp.Matrix([0, 0, s15 / 3]),
        ]

    def atoms_d():
        s2, s3, s5 = sp.sqrt(2), sp.sqrt(3), sp.sqrt(5)
        a = s2 * s3 * s5 / 6
        b = s2 * s3 / 2
        return [
            sp.Matrix([a, b, 0]),
            sp.Matrix([a, -b, 0]),
            sp.Matrix([a, -b, 0]),
            sp.Matrix([a, b, 0]),
            sp.Matrix([2 * s3 / 3, 0, s3]),
            sp.Matrix([2 * s3 / 3, 0, -s3]),
        ]

    def atoms_b():
        s2, s3, s5 = sp.sqrt(2), sp.sqrt(3), sp.sqrt(5)
        return [
            sp.Matrix([s3 * s5 / 3, 0, 0]),
            sp.Matrix([s3 * s5 / 3, 0, 0]),
            sp.Matrix([-(s2 * s3 / 3), s3, 0]),
            sp.Matrix([s2 * s3 / 3, 0, s3]),
            sp.Matrix([s2 * s3 / 3, s3, 0]),
            sp.Matrix([-(s2 * s3 / 3), 0, s3]),
        ]

    def summarize(atoms):
        num = 0
        den = 0
        n_zero = 0
        n_pos = 0
        bad = []
        phi_gap = []
        for trip in TRIPLES:
            S = sp.zeros(3)
            for idx in trip:
                g = atoms[idx]
                S += g * g.T
            d = sp.factor(sp.simplify(S.det()))
            if d == 0:
                n_zero += 1
                continue
            n_pos += 1
            # λ_min = 1 iff det(S-I)=0 and S-I is positive semidefinite on the
            # quadratic form, which for a tie we test by the characteristic
            # polynomial having root 1 and the other two roots ≥ 1.
            gap = sp.simplify((S - sp.eye(3)).det())
            char = S.charpoly(sp.symbols("x"))
            # eigenvalues via minimal polynomial factor
            ev = S.eigenvals()
            lams = []
            for val, mult in ev.items():
                lams.extend([sp.simplify(val)] * mult)
            lmin = min(lams, key=lambda z: float(z.evalf(30)))
            den += d
            num += d * (lmin - 1)
            if sp.simplify(lmin - 1) != 0:
                bad.append({"trip": list(trip), "det": str(d), "lmin": str(lmin), "gap_det": str(sp.factor(gap))})
            phi_gap.append(sp.simplify(lmin - 1))
        slack = sp.simplify(num) if den != 0 else None
        # If every positive-det triple has λ=1, num is identically 0.
        return {
            "n_zero_det": n_zero,
            "n_pos_det": n_pos,
            "slack": str(sp.factor(sp.together(slack))) if slack is not None else None,
            "n_not_one": len(bad),
            "not_one": bad[:6],
        }

    return {
        "tie_C": summarize(atoms_c()),
        "tie_D": summarize(atoms_d()),
        "tie_B": summarize(atoms_b()),
    }


def dyadic_mp(dps: int = 40) -> dict:
    import mpmath as mp

    mp.mp.dps = dps
    weights = [mp.mpf(21) / 32, mp.mpf(3) / 32, mp.mpf(3) / 64, mp.mpf(1) / 64, mp.mpf(3) / 64, mp.mpf(9) / 64]
    raw = [
        [mp.mpf(-29) / 32, mp.mpf(1) / 8, mp.mpf(-3) / 4],
        [mp.mpf(-41) / 32, mp.mpf(73) / 64, mp.mpf(65) / 64],
        [mp.mpf(73) / 32, mp.mpf(85) / 64, mp.mpf(-103) / 64],
        [mp.mpf(-85) / 64, mp.mpf(-7) / 2, mp.mpf(125) / 64],
        [mp.mpf(71) / 64, mp.mpf(7) / 16, mp.mpf(-143) / 64],
        [mp.mpf(-1) / 8, mp.mpf(61) / 32, mp.mpf(59) / 64],
    ]
    F = mp.matrix(3)
    for w, g in zip(weights, raw):
        for i in range(3):
            for j in range(3):
                F[i, j] += w * g[i] * g[j]
    evals, evecs = mp.eigsy(F)
    inv = mp.diag([1 / mp.sqrt(ev) for ev in evals])
    whit = evecs * inv * evecs.T
    atoms = []
    for g in raw:
        v = whit * mp.matrix(g)
        atoms.append(v)
    # Parseval of whitened, unweighted by the original weights: sum w γ γ^T = I
    # γ = F^{-1/2} g, and F = sum w g g^T, so sum w γ γ^T = I.
    # Domination uses the atoms γ themselves, S_C = sum_{i in C} γ_i γ_i^T.
    num = mp.mpf(0)
    den = mp.mpf(0)
    best = -mp.inf
    trip_025 = None
    for trip in TRIPLES:
        S = mp.matrix(3)
        for idx in trip:
            v = atoms[idx]
            for i in range(3):
                for j in range(3):
                    S[i, j] += v[i] * v[j]
        evs = sorted(mp.eigsy(S)[0])
        lam = evs[0]
        gd = evs[0] * evs[1] * evs[2]
        best = max(best, lam)
        if gd > mp.mpf("1e-30"):
            num += gd * lam
            den += gd
        if trip == (0, 2, 5):
            trip_025 = lam
    avg = num / den
    return {
        "dps": dps,
        "phi": mp.nstr(best, 25),
        "avg": mp.nstr(avg, 25),
        "slack": mp.nstr(avg - 1, 25),
        "phi_minus_4_3": mp.nstr(best - mp.mpf(4) / 3, 15),
        "avg_minus_24_25": mp.nstr(avg - mp.mpf(24) / 25, 15),
        "lam_025": mp.nstr(trip_025, 25),
        "lam_025_minus_4_3": mp.nstr(trip_025 - mp.mpf(4) / 3, 15),
    }


def haar_scan(n: int, rng: np.random.Generator) -> dict:
    n_break = 0
    n_under_24 = 0
    n_phi_ok = 0
    worst_slack = 0.0
    min_pos = 20
    n_pos_lt_8 = 0
    n_pos_lt_8_generic = 0
    barg_hist = {}
    for _ in range(n):
        q, _ = np.linalg.qr(rng.normal(size=(6, 3)))
        w = rng.random(6) + 0.02
        w = w / w.sum()
        atoms = q / np.sqrt(w)[:, None]
        st = plucker_stats(atoms)
        bg = bargmann_count(atoms)
        if st["phi"] >= 1 - 1e-8:
            n_phi_ok += 1
            if st["slack"] < -1e-8:
                n_break += 1
            if st["slack"] < 24 / 25 - 1:
                n_under_24 += 1
            worst_slack = min(worst_slack, st["slack"])
        key = bg["n_pos"]
        barg_hist[key] = barg_hist.get(key, 0) + 1
        if key < min_pos:
            min_pos = key
        if key < 8:
            n_pos_lt_8 += 1
            if bg["n_zero"] == 0:
                n_pos_lt_8_generic += 1
    return {
        "n": n,
        "n_phi_ok": n_phi_ok,
        "n_plucker_break": n_break,
        "n_avg_under_24_25": n_under_24,
        "worst_slack": worst_slack,
        "bargmann_min_positive": min_pos,
        "n_bargmann_lt_8": n_pos_lt_8,
        "n_bargmann_lt_8_no_zero": n_pos_lt_8_generic,
        "bargmann_hist": {str(k): barg_hist[k] for k in sorted(barg_hist)},
    }


def perturb_ties(rng: np.random.Generator) -> dict:
    families = {
        "tie_C": ev.split_tie_c(),
        "tie_D": ev.split_tie_d(),
        "tie_B": ev.uniform_tie_qsqrt5(),
        "split_tetra": ev.split_tetra(),
    }
    report = {}
    for name, (atoms0, w0) in families.items():
        best = None
        n_under = 0
        n_ok = 0
        for scale in (1e-4, 1e-3, 1e-2, 0.05, 0.15, 0.4):
            for _ in range(40):
                raw = atoms0 + scale * rng.normal(size=atoms0.shape)
                w = np.clip(w0 + scale * rng.normal(size=6), 1e-4, None)
                w = w / w.sum()
                whitened = ev.whiten(raw, w)
                if whitened is None:
                    continue
                st = plucker_stats(whitened)
                if st["phi"] < 1 - 1e-7:
                    continue
                n_ok += 1
                if st["below_24_25"]:
                    n_under += 1
                if best is None or st["slack"] < best["slack"]:
                    best = {"scale": scale, **st}
        report[name] = {"n_phi_ok": n_ok, "n_under_24_25": n_under, "best": best}
    return report


def scaling_identity():
    # 186624 = 9**6 * 256/729
    num = 9**6 * 256
    den = 729
    return {"value": num // den, "exact": num % den == 0 and num // den == 186624}


def main():
    rng = np.random.default_rng(20260101)
    neon = neon_integer_frame()
    # Drop the integer matrices before JSON.
    neon_rows = neon.pop("rows")
    slack_bound = neon_plucker_slack_bound(neon_rows)
    # Representative eigenvalue enclosures, one per det class.
    seen = set()
    samples = []
    enclosures = neon_eigen_enclosures(neon_rows)
    for row in enclosures:
        key = row.get("detS", "0")
        if key in seen:
            continue
        seen.add(key)
        samples.append(row)
    census = switching_census()
    haar = haar_scan(10000, rng)
    pert = perturb_ties(rng)
    # Named float screens
    named = {}
    for name, design in (
        ("tie_C", ev.split_tie_c()),
        ("tie_D", ev.split_tie_d()),
        ("tie_B", ev.uniform_tie_qsqrt5()),
        ("split_tetra", ev.split_tetra()),
        ("icosa", ev.icosa_design()),
        ("trine", ev.trine_design()),
        ("padded", ev.padded_sic_design()),
    ):
        atoms, _w = design
        named[name] = {"plucker": plucker_stats(atoms), "bargmann": bargmann_count(atoms)}
    # Neon float atoms for Bargmann / phi cross-check
    scale = np.sqrt(6.0) / 34.0
    cols = np.array(
        [
            [17, 17, 12],
            [17, -17, -12],
            [-17, -17, 12],
            [-17, 17, -12],
            [0, 0, 16],
            [0, 0, 18],
        ],
        dtype=float,
    )
    neon_atoms = scale * cols
    neon_float = {"plucker": plucker_stats(neon_atoms), "bargmann": bargmann_count(neon_atoms)}
    exact = exact_tie_slack()
    dyadic = dyadic_mp(40)
    payload = {
        "scaling_186624": scaling_identity(),
        "neon_groups": {k: v for k, v in neon["groups"].items()},
        "neon_parseval_int": neon["parseval_int"],
        "neon_n_zero_det": neon["n_zero_det"],
        "neon_eig_samples": samples,
        "neon_slack_bound": slack_bound,
        "neon_float": neon_float,
        "switching": census,
        "haar_10000": haar,
        "perturb": pert,
        "named_float": named,
        "exact_ties": exact,
        "dyadic_mp": dyadic,
    }
    path = Path(__file__).resolve().parent / "plucker_bargmann.json"
    with open(path, "w") as fh:
        json.dump(payload, fh, indent=2)
    print(json.dumps({
        "scaling": payload["scaling_186624"],
        "neon_parseval": neon["parseval_int"],
        "neon_n_zero": neon["n_zero_det"],
        "neon_groups_sizes": {k: len(v) for k, v in neon["groups"].items()},
        "neon_slack": slack_bound,
        "neon_float": neon_float,
        "switching": census,
        "haar": haar,
        "perturb_best": {k: v["best"] for k, v in pert.items()},
        "perturb_counts": {k: {"ok": v["n_phi_ok"], "under": v["n_under_24_25"]} for k, v in pert.items()},
        "named_barg": {k: v["bargmann"] for k, v in named.items()},
        "named_plucker": {k: v["plucker"] for k, v in named.items()},
        "exact": exact,
        "dyadic": dyadic,
    }, indent=2, default=str))
    print("WROTE", path)


if __name__ == "__main__":
    main()
