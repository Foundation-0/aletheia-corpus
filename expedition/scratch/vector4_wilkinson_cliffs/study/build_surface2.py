"""Surface 2: orbital conjunction covariance ellipsoids (3D Mahalanobis screening).

Geometry (exact rational, built in instances.py)
  At closest approach both objects share the radial direction, so in the primary's
  RTN frame the combined covariance is
      C = diag(r1, t1, n1) + Rx(phi) diag(r2, t2, n2) Rx(phi)^T,
  where Rx(phi) rotates about the radial axis by the crossing angle phi, with
  tan(phi/2) = m rational. The relative velocity is proportional to (0, -m, 1), and
  the miss vector r = (rho_R, rho_T, m rho_T) is exactly perpendicular to it.
  The ECI-like frame applies an exact rational rotation Q (from an integer
  quaternion): C' = Q C Q^T, r' = Q r.
  Anisotropy a = t1 / r1 runs over 1e6..1e15 (1e16 is a labelled stress level);
  the "well" set is a well-tracked pair within a factor of ten of isotropic.

Decision
  inside(C, r, R2)  <=>  r^T C^{-1} r <= R2  (C > 0)
                    <=>  det [[C, r], [r^T, R2]] >= 0   (Schur complement)
  R2 = fl(d2 (1 + eta)) is planted at relative margin eta from the exact d2 of the
  binary64 data (C and r as LAPACK receives them).

Covariance validity family
  C = Q diag(1e8, 1e4, +/- rho 1e8) Q^T, rho from 1e-4 down to 1e-17; probes whether
  dsyevd / dpotrf accept or reject the binary64 covariance.

usage: python3 -I -B build_surface2.py OUT.json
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
gm = ins.gm

import numpy as np  # noqa: E402

ANISO = [10 ** 6, 10 ** 8, 10 ** 10, 10 ** 12, 10 ** 14, 10 ** 15, 10 ** 16]
CROSS_M = [Fraction(1, 100), Fraction(1, 10000)]
ETA_CTRL = [Fraction(1, 10 ** 2), Fraction(1, 10 ** 4)]
ETA_NEAR = [Fraction(1, 10 ** e) for e in (6, 8, 10, 12, 14, 15, 16)]
ETA_WELL = [Fraction(1, 10 ** e) for e in (1, 2, 3, 4)]
RHO_CTRL = [Fraction(1, 10 ** 4), Fraction(1, 10 ** 6)]
RHO_NEAR = [Fraction(1, 10 ** e) for e in (12, 13, 14, 15, 16, 17)]
frac_str = ins.frac_str


def classify(exact_flag, float_flag, err, warn):
    if err is not None or warn:
        return None if float_flag == exact_flag else "B"
    return None if float_flag == exact_flag else "A"


def exact_screen(Cd, rdd, R2d):
    In = ec.inertia(Cd, third_oracle_max_n=3)
    out = {"inertia": list(In)}
    if In != (3, 0, 0):
        return out
    x = [row[0] for row in gm.solve_exact(Cd, [[v] for v in rdd])]
    d2 = ins.dot(rdd, x)
    margin = R2d - d2
    Bm = ins.bordered(Cd, rdd, R2d)
    detB = ec.det_fraction_lu(Bm)
    detC = ec.det_fraction_lu(Cd)
    bord_ok = detB == detC * margin and ec.det_sign(Bm) == ec.sign(margin)
    xx = ins.dot(x, x)
    Cinv_x = [row[0] for row in gm.solve_exact(Cd, [[v] for v in x])]
    q = ins.dot(x, Cinv_x) / xx
    f2 = ec.frob2(Cd)
    scaled = 3 * sum(Cd[i][i] * x[i] * x[i] for i in range(3))
    blo, bhi = ec.sigma_min_bracket(Bm, mant_bits=6, lo_exp=-260, hi_exp=120)
    out.update({"d2": frac_str(d2), "margin_sign": ec.sign(margin), "bordered_identity": bord_ok,
                "x_norm2": frac_str(xx), "q": frac_str(q), "frob2": frac_str(f2),
                "tube_coord_sq": frac_str(margin * margin / (ec.U64 ** 2 * f2 * xx * xx)),
                "scaled_tube_coord_sq": frac_str(margin * margin / (ec.U64 ** 2 * scaled * scaled)),
                "bord_sigma_lo": frac_str(blo), "bord_sigma_hi": frac_str(bhi),
                "bord_frob2": frac_str(ec.frob2(Bm))})
    return out


def screen_record(aniso, m, frame, geom, eta, regime):
    C, r, Cd, rdd, R2d = ins.screen_data(aniso, m, frame, geom, eta)
    A, rv = lp.to_f64(Cd), np.array([float(v) for v in rdd])
    ex = exact_screen(Cd, rdd, R2d)
    pr = lp.solve_probes(A, rv)
    bord = lp.to_f64(ins.bordered(Cd, rdd, R2d))
    pb = lp.probe_det(bord)
    rec = {"aniso": str(aniso), "m": frac_str(m), "frame": frame, "geom": geom, "eta": frac_str(eta),
           "regime": regime, "R2": float(R2d).hex(), "exact": ex, "lapack": pr, "bordered": pb,
           "data_sha256": lp.digest(A, rv, np.array([float(R2d)]))}
    if "margin_sign" not in ex:
        rec["skipped"] = "binary64 covariance is not positive definite over Q"
        rec["cat"] = {}
        return rec
    ex_inside = 1 if ex["margin_sign"] >= 0 else -1
    cats = {}
    for path in ("chol", "cho", "solve", "eig"):
        v = pr[path + "_d2"]
        fl_inside = None if v is None else (1 if ec.parse_hex_float(v) <= R2d else -1)
        cats[path] = classify(ex_inside, fl_inside, pr[path + "_err"], pr[path + "_warn"])
    bs = None if pb["det"] is None else (1 if ec.parse_hex_float(pb["det"]) >= 0 else -1)
    cats["bordered_det"] = classify(ex_inside, bs, pb["det_err"], pb["det_warn"])
    rec["cat"] = cats
    if any(cats.values()):
        xe = [row[0] for row in gm.solve_exact(C, [[v] for v in r])]
        rec["phys_inside"] = 1 if R2d - ins.dot(r, xe) >= 0 else -1
        rec["faithful"] = rec["phys_inside"] == ex_inside
    return rec


def validity_record(qi, rho, sgn, regime):
    C, Cd = ins.validity_matrix(qi, rho, sgn)
    A = lp.to_f64(Cd)
    In = ec.inertia(Cd, third_oracle_max_n=3)
    pd = 1 if In == (3, 0, 0) else -1
    phys_pd = 1 if sgn > 0 else -1
    pr = lp.probe_sym(A)
    lam_hat = None if pr["eigh_min"] is None else ec.parse_hex_float(pr["eigh_min"])
    lo, hi = ec.sigma_min_bracket(Cd, mant_bits=10, lo_exp=-200, hi_exp=80)
    eig_flag = None if lam_hat is None else (1 if lam_hat > 0 else -1)
    return {"quat": qi, "rho": frac_str(rho), "sign": sgn, "regime": regime,
            "exact_inertia": list(In), "exact_pd": pd, "phys_pd": phys_pd, "faithful": pd == phys_pd,
            "lapack": pr, "mat_sha256": lp.digest(A), "sigma_lo": frac_str(lo), "sigma_hi": frac_str(hi), "frob2": frac_str(ec.frob2(Cd)),
            "cat_eigh": classify(pd, eig_flag, pr["eigh_err"], pr["eigh_warn"]),
            "cat_chol": None if (1 if pr["chol_ok"] else -1) == pd else ("A" if pr["chol_ok"] else "B")}


def main(argv):
    if len(argv) < 2:
        raise SystemExit(__doc__)
    screens = []
    for a in ANISO:
        for m in CROSS_M:
            for frame in ("rtn", "eci"):
                for geom in ins.GEOMS:
                    for eta in ETA_CTRL + ETA_NEAR:
                        for sgn in (1, -1):
                            regime = "control" if eta in ETA_CTRL else "near"
                            screens.append(screen_record(a, m, frame, geom, sgn * eta, regime))
    for m in CROSS_M:
        for frame in ("rtn", "eci"):
            for geom in ins.GEOMS:
                for eta in ETA_WELL:
                    for sgn in (1, -1):
                        screens.append(screen_record("well", m, frame, geom, sgn * eta, "well"))
    validity = []
    for qi in range(len(ins.QUATS)):
        for rho in RHO_CTRL + RHO_NEAR:
            for sgn in (1, -1):
                validity.append(validity_record(qi, rho, sgn, "control" if rho in RHO_CTRL else "near"))
    out = {"surface": 2, "env": lp.env_record(), "screens": screens, "validity": validity}
    with open(argv[1], "w") as fh:
        json.dump(out, fh, sort_keys=True, separators=(",", ":"))
        fh.write("\n")
    print("screens", len(screens), "validity", len(validity))


if __name__ == "__main__":
    main(sys.argv)
