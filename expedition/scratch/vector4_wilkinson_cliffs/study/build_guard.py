"""Surface 3 guard: accept a float64 definiteness verdict only with an exact certificate.

For every symmetric definiteness decision of Surfaces 1 and 2 (Kuramoto Hessians,
planted motifs, covariance validity) the binary64 matrix H is
rebuilt exactly and dsyevd returns (lam_min, v_min). Then
  lam_min > 0 : s = fl(lam_min / 2); exact inertia of H - s I equal to (n, 0, 0)
                certifies H > 0 with margin lambda_min(H) > s   (shift certificate)
  lam_min < 0 : exact Rayleigh quotient v^T H v < 0 certifies H is not positive
                definite                                          (Rayleigh certificate)
  otherwise, or if the certificate fails: escalate to exact inertia.
No accepted verdict can be a sign flip, because every acceptance carries an exact
certificate. (Conjunction screening is a 3x3 decision; there the exact rational solve
itself is the guard.) The output records the certificate data so the stdlib verifier can recheck
each one. A matched-rate null escalates the same number of instances uniformly at random
(SHA-256 ranking with a fixed seed) and counts the flips it would have let through.

usage: python3 -I -B build_guard.py OUT.json SURFACE1.json SURFACE2.json MOTIFS.json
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
import scipy.linalg as sla  # noqa: E402

NULL_SEED = 20261216


def instances(s1, s2, mo, data):
    """Yield (id, exact binary64 matrix, exact PD flag)."""
    fams = {f["family"]: f for f in s1["families"]}
    for k, r in enumerate(s1["records"]):
        if r["kind"] != "kur":
            continue
        f = fams[r["family"]]
        case = ins.grid_case(data, f["case"], f["drop"])
        _, Hd = ins.kur_matrix(case, ins.parse_frac(r["param"]))
        yield "s1:%d" % k, Hd, r["exact_pd"]
    for k, r in enumerate(mo["records"]):
        L, _ = ins.motif_matrix(r["motif"], r["n"], ins.parse_frac(r["w"]))
        yield "mo:%d" % k, L, r["exact_pd"]
    for k, r in enumerate(s2["validity"]):
        _, Cd = ins.validity_matrix(r["quat"], ins.parse_frac(r["rho"]), r["sign"])
        yield "va:%d" % k, Cd, r["exact_pd"]


def guard_one(M):
    A = lp.to_f64(M)
    w, V = sla.eigh(A, driver="evd")
    lam = float(w[0])
    out = {"lam": lam.hex()}
    n = len(M)
    if lam > 0:
        s = Fraction(lam / 2)
        out["shift"] = (lam / 2).hex()
        if ec.inertia_fast(ec.shifted(M, s)) == (n, 0, 0):
            out["cert"], out["verdict"] = "shift", 1
            return out, 1
    elif lam < 0:
        v = [Fraction(float(x)) for x in V[:, 0]]
        out["vec"] = [float(x).hex() for x in V[:, 0]]
        Mv = ins.matvec(M, v)
        if ins.dot(v, Mv) < 0:
            out["cert"], out["verdict"] = "rayleigh", -1
            return out, -1
    In = ec.inertia_fast(M)
    out["cert"] = "escalated"
    out["verdict"] = 1 if In == (n, 0, 0) else -1
    return out, 1 if lam > 0 else -1


def main(argv):
    if len(argv) < 5:
        raise SystemExit(__doc__)
    load = lambda p: json.load(open(p))
    s1, s2, mo = load(argv[2]), load(argv[3]), load(argv[4])
    data = gm.load_cases(os.path.join(HERE, "data", "ieee_cases.json"))
    rows = []
    for iid, M, exact_pd in instances(s1, s2, mo, data):
        g, float_flag = guard_one(M)
        g.update({"id": iid, "exact_pd": exact_pd, "float_flip": float_flag != exact_pd})
        if g["verdict"] != exact_pd:
            raise RuntimeError("guard verdict disagrees with exact verdict at " + iid)
        rows.append(g)
    flips = [r for r in rows if r["float_flip"]]
    esc = [r for r in rows if r["cert"] == "escalated"]
    chosen = ins.null_choice(len(rows), len(esc), NULL_SEED)
    survive_null = sum(1 for i, r in enumerate(rows) if r["float_flip"] and i not in chosen)
    summary = {"instances": len(rows), "float_flips": len(flips), "escalated": len(esc),
               "certified_shift": sum(r["cert"] == "shift" for r in rows),
               "certified_rayleigh": sum(r["cert"] == "rayleigh" for r in rows),
               "flips_escalated": sum(1 for r in flips if r["cert"] == "escalated"),
               "flips_surviving_guard": sum(1 for r in rows if r["verdict"] != r["exact_pd"]),
               "flips_surviving_random_null": survive_null,
               "null_seed": NULL_SEED}
    out = {"surface": 3, "env": lp.env_record(), "summary": summary, "rows": rows}
    with open(argv[1], "w") as fh:
        json.dump(out, fh, sort_keys=True, separators=(",", ":"))
        fh.write("\n")
    print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main(sys.argv)
