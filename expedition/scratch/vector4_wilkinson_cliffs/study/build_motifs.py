"""Planted-boundary Kuramoto motifs (ring, radial path, 3x3 mesh) with one stressed line.

A line whose phase difference exceeds 90 degrees carries a negative Hessian weight -w.
For a connected network whose other weights are positive, the grounded Laplacian is
positive definite iff w < 1 / R_eff(u, v), with R_eff the effective resistance between
the stressed line's ends in the network without that line, and singular at equality
(Zelazo and Buerger, 2014). For a radial (tree) motif the stressed line is a bridge,
R_eff is infinite and the boundary is w* = 0.

Levels: w = w* (1 + j 2^-p), j = +/-1, p in CTRL_P (controls) or NEAR_P (planted cliffs),
rounded to the grid 2^-50 so every Laplacian entry is exactly a binary64 value (the
script refuses to run otherwise). The analytic sign compares that w with w* exactly.

usage: python3 -I -B build_motifs.py OUT.json
"""
import importlib.util
import json
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))


def _load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + ".py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


lp = _load("lapack_probe")
ins = _load("instances")
ec = ins.ec

CTRL_P = [3, 6, 13]
NEAR_P = [40, 43, 46, 48, 50, 52, 53]
SPECS = [("ring", 5), ("ring", 9), ("ring", 17), ("radial", 8), ("radial", 16), ("mesh", 9)]


def main(argv):
    if len(argv) < 2:
        raise SystemExit(__doc__)
    recs = []
    for kind, n in SPECS:
        _, _, wstar = ins.motif_setup(kind, n)
        for p in CTRL_P + NEAR_P:
            for j in (-1, 1):
                w = ins.motif_weight(wstar, p, j)
                L, _ = ins.motif_matrix(kind, n, w)
                A = lp.to_f64(L)
                if [[Fraction(A[a, b]) for b in range(A.shape[1])] for a in range(A.shape[0])] != L:
                    raise RuntimeError("motif matrix is not exactly binary64")
                In = ec.inertia(L, third_oracle_max_n=16)
                pd = 1 if In == (n - 1, 0, 0) else -1
                analytic = 1 if w < wstar else -1
                pr = lp.probe_sym(A)
                lam = None if pr["eigh_min"] is None else ec.parse_hex_float(pr["eigh_min"])
                eig_flag = None if lam is None else (1 if lam > 0 else -1)
                lo, hi = ec.sigma_min_bracket(L, mant_bits=6, lo_exp=-260, hi_exp=40)
                if eig_flag == pd:
                    cat_eigh = None
                else:
                    cat_eigh = "B" if (pr["eigh_err"] or pr["eigh_warn"]) else "A"
                chol_flag = 1 if pr["chol_ok"] else -1
                recs.append({"motif": kind, "n": n, "p": p, "j": j, "w": ins.frac_str(w),
                             "wstar": ins.frac_str(wstar), "regime": "control" if p in CTRL_P else "near",
                             "exact_inertia": list(In), "exact_pd": pd, "analytic_pd": analytic,
                             "lapack": pr, "mat_sha256": lp.digest(A), "sigma_lo": ins.frac_str(lo), "sigma_hi": ins.frac_str(hi),
                             "frob2": ins.frac_str(ec.frob2(L)), "cat_eigh": cat_eigh,
                             "cat_chol": None if chol_flag == pd else ("A" if pr["chol_ok"] else "B")})
    out = {"surface": "1-motifs", "env": lp.env_record(), "records": recs}
    with open(argv[1], "w") as fh:
        json.dump(out, fh, sort_keys=True, separators=(",", ":"))
        fh.write("\n")
    print("motif records", len(recs))


if __name__ == "__main__":
    main(sys.argv)
