"""Surface 1: AC power-flow Jacobians and Kuramoto swing Hessians on IEEE 14/30/57-bus data.

For each family (case, optional N-1 branch outage, path) this script
  1. locates the first boundary crossing on the path (det J(t) = 0 for power flow,
     lambda_min H(s) = 0 for Kuramoto) and certifies an exact dyadic bracket of it
     with exact rational arithmetic on the unrounded physical matrix;
  2. samples dyadic path points near the boundary and well away from it;
  3. rounds each exact physical matrix to binary64 (round to nearest), checks that
     the rounding done by Python equals the zero-float rounding in grid_model, and
     hands the same binary64 matrix to SciPy/LAPACK (getrf det, dsyevd, dpotrf,
     float64 Kron reduction);
  4. computes the exact verdict for that binary64 matrix with two independent exact
     oracles, classifies every disagreement as Category A (silent: no warning, no
     exception) or Category B (warned), and for disagreements also computes the
     exact verdict of the unrounded physical matrix ("faithful" when they agree).

usage: python3 -I -B build_surface1.py OUT.json [--quick]
"""
import importlib.util
import json
import os
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))


def _load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + ".py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


lp = _load("lapack_probe")  # sets single-threaded BLAS before numpy loads
ec = _load("exact_core")
gm = _load("grid_model")

import numpy as np  # noqa: E402

U = ec.U64
NEAR_K = list(range(26, 57))   # offsets 2^-k around the bracket midpoint
CTRL_K = [3, 4, 5, 6, 7]       # control offsets well away from the boundary


def frac_str(x):
    x = Fraction(x)
    return "%d/%d" % (x.numerator, x.denominator)


def connected_without(case_data, drop):
    buses = [int(b[0]) for b in case_data["bus"]]
    adj = {b: set() for b in buses}
    for k, br in enumerate(case_data["branch"]):
        if k == drop:
            continue
        a, b = int(br[0]), int(br[1])
        adj[a].add(b)
        adj[b].add(a)
    seen, stack = {buses[0]}, [buses[0]]
    while stack:
        v = stack.pop()
        for w in adj[v]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    return len(seen) == len(buses)


# --------------------------------------------------------------------------
# exact physical sign functions
# --------------------------------------------------------------------------
def pf_phys_sign(case, t):
    return ec.sign(ec.det_bareiss(ec.to_int_rows(case.pf_jacobian(t))))


def kur_phys_pd(case, s):
    p, z, n = ec.inertia_fast(case.kuramoto_hessian(s))
    return 1 if (z == 0 and n == 0) else -1


def locate(phys, float_sign, p0, p1, steps, tight_exp):
    """First sign change of float_sign on [p0, p1], refined to an exact dyadic
    bracket (lo, hi) with phys(lo) != phys(hi) and hi - lo = 2^-tight_exp."""
    grid = np.linspace(p0, p1, steps)
    vals = [float_sign(Fraction(float(g))) for g in grid]
    idx = next(i for i in range(len(vals) - 1) if vals[i] != vals[i + 1])
    a, b = Fraction(float(grid[idx])), Fraction(float(grid[idx + 1]))
    sa = vals[idx]
    for _ in range(60):
        m = (a + b) / 2
        m = Fraction(float(m))
        if m in (a, b):
            break
        if float_sign(m) == sa:
            a = m
        else:
            b = m
    centre = Fraction(float((a + b) / 2))
    width = Fraction(1, 2 ** 34)
    while True:
        lo, hi = centre - width, centre + width
        slo, shi = phys(lo), phys(hi)
        if slo != shi:
            break
        width *= 16
        if width > Fraction(1, 16):
            raise RuntimeError("exact bracket not found")
    while hi - lo > Fraction(1, 2 ** tight_exp):
        m = (lo + hi) / 2
        sm = phys(m)
        if sm == slo:
            lo = m
        else:
            hi = m
    return lo, hi, slo, shi


# --------------------------------------------------------------------------
# record builders
# --------------------------------------------------------------------------
def check_rounding(M_exact, A):
    """Python's float() rounding must equal the zero-float round_binary64."""
    n = len(M_exact)
    for i in range(n):
        for j in range(len(M_exact[i])):
            if Fraction(A[i, j]) != gm.round_binary64(M_exact[i][j]):
                raise RuntimeError("rounding mismatch at (%d, %d)" % (i, j))


def tube(Md, hint_absmin):
    """Exact dyadic bracket of sigma_min(Md) and ||Md||_F^2 (symmetric Md)."""
    if hint_absmin is None or hint_absmin == 0:
        e = -60
    else:
        e = int(np.floor(np.log2(abs(hint_absmin))))
    lo, hi = ec.sigma_min_bracket(Md, mant_bits=6, lo_exp=e - 24, hi_exp=e + 24)
    f2 = ec.frob2(Md)
    return lo, hi, f2


def classify(exact_flag, float_flag, err, warn):
    """exact_flag/float_flag in {+1 stable/positive, -1, 0}. Returns None (agree), 'A' or 'B'."""
    if err is not None or warn:
        return None if float_flag == exact_flag else "B"
    if float_flag == exact_flag:
        return None
    return "A"


def pf_record(case, fam, t, regime, k, second_oracle):
    J = case.pf_jacobian(t)
    A = lp.to_f64(J)
    check_rounding(J, A)
    Jd = [[Fraction(A[i, j]) for j in range(A.shape[1])] for i in range(A.shape[0])]
    sx = ec.det_sign(Jd, second_oracle=second_oracle)
    pr = lp.probe_det(A)
    sdet = None if pr["det"] is None else ec.sign(ec.parse_hex_float(pr["det"]))
    rec = {"family": fam, "param": frac_str(t), "regime": regime, "k": k,
           "exact_det_sign": sx, "lapack": pr, "mat_sha256": lp.digest(A),
           "cat_det": classify(sx, sdet, pr["det_err"], pr["det_warn"]),
           "cat_lu": classify(sx, pr["lu_sign"], pr["lu_err"], pr["lu_warn"])}
    if rec["cat_det"] or rec["cat_lu"]:
        rec["phys_det_sign"] = pf_phys_sign(case, t)
        rec["faithful"] = rec["phys_det_sign"] == sx
    return rec


def kur_record(case, fam, s, regime, k, gens, loads, want_tube):
    H = case.kuramoto_hessian(s)
    A = lp.to_f64(H)
    check_rounding(H, A)
    Hd = [[Fraction(A[i, j]) for j in range(A.shape[1])] for i in range(A.shape[0])]
    In = ec.inertia(Hd)
    pd = 1 if (In[1] == 0 and In[2] == 0) else -1
    dsign = 0 if In[1] else (-1 if In[2] % 2 else 1)
    pr = lp.probe_sym(A)
    pk = lp.probe_kron(A, gens, loads)
    lam = None if pr["eigh_min"] is None else ec.parse_hex_float(pr["eigh_min"])
    eig_flag = None if lam is None else (1 if lam > 0 else -1)
    chol_flag = 1 if pr["chol_ok"] else -1
    sdet = None if pr["det"] is None else ec.sign(ec.parse_hex_float(pr["det"]))
    kron_flag = None
    if pk.get("kron_S_min") is not None:
        smin = ec.parse_hex_float(pk["kron_S_min"])
        emin = ec.parse_hex_float(pk["kron_Aee_min"])
        kron_flag = 1 if (smin > 0 and emin > 0) else -1
    rec = {"family": fam, "param": frac_str(s), "regime": regime, "k": k,
           "exact_inertia": list(In), "exact_pd": pd, "lapack": pr, "kron": pk,
           "mat_sha256": lp.digest(A),
           "cat_eigh": classify(pd, eig_flag, pr["eigh_err"], pr["eigh_warn"]),
           "cat_chol": None if chol_flag == pd else ("A" if pr["chol_ok"] else "B"),
           "cat_det": classify(dsign, sdet, pr["det_err"], pr["det_warn"]),
           "cat_kron": classify(pd, kron_flag, pk.get("kron_err"), pk.get("kron_warn"))}
    # exact Haynsworth inertia additivity across the Kron-Schur split
    Aee = gm.submatrix(Hd, loads, loads)
    In_ee = ec.inertia_fast(Aee)
    if In_ee[1] == 0:
        S = gm.kron_reduce(Hd, gens, loads)
        In_S = ec.inertia_fast(S)
        rec["haynsworth_ok"] = [In_ee[0] + In_S[0], In_ee[1] + In_S[1], In_ee[2] + In_S[2]] == list(In)
        rec["kron_Aee_inertia"] = list(In_ee)
    if want_tube:
        lo, hi, f2 = tube(Hd, float(np.min(np.abs(np.linalg.eigvalsh(A)))))
        rec["sigma_lo"], rec["sigma_hi"], rec["frob2"] = frac_str(lo), frac_str(hi), frac_str(f2)
    if any(rec[c] for c in ("cat_eigh", "cat_chol", "cat_det", "cat_kron")):
        rec["phys_pd"] = kur_phys_pd(case, s)
        rec["faithful"] = rec["phys_pd"] == pd
    return rec


def samples(lo, hi):
    mid = (lo + hi) / 2
    out = []
    for k in NEAR_K:
        for j in (-1, 1):
            out.append(("near", k, mid + j * Fraction(1, 2 ** k)))
    for k in CTRL_K:
        for j in (-1, 1):
            out.append(("control", k, mid + j * Fraction(1, 2 ** k)))
    return out


def main(argv):
    if len(argv) < 2:
        raise SystemExit(__doc__)
    quick = "--quick" in argv
    data = gm.load_cases(os.path.join(HERE, "data", "ieee_cases.json"))
    t_start = time.time()
    plan_pf = [("case14", None)] + [("case14", k) for k in range(20)] + \
              [("case_ieee30", None), ("case_ieee30", 0), ("case_ieee30", 1)]
    plan_kur = [("case14", None)] + [("case14", k) for k in range(20)] + \
               [("case_ieee30", None), ("case_ieee30", 0), ("case_ieee30", 1), ("case57", None)]
    if quick:
        plan_pf, plan_kur = plan_pf[:2], plan_kur[:2]
    families, records = [], []
    for name, drop in plan_pf:
        cd = data["cases"][name]
        if drop is not None and not connected_without(cd, drop):
            continue
        case = gm.Case(cd, drop=drop)
        fam = "pf:%s:%s" % (name, "base" if drop is None else "n1-%d" % drop)
        fsign = lambda t, c=case: int(np.linalg.slogdet(lp.to_f64(c.pf_jacobian(t)))[0])
        lo, hi, slo, shi = locate(lambda t, c=case: pf_phys_sign(c, t), fsign, 0.0, 0.95, 96, 60)
        families.append({"family": fam, "kind": "pf", "case": name, "drop": drop,
                         "bracket": [frac_str(lo), frac_str(hi)], "sign_lo": slo, "sign_hi": shi,
                         "dim": 2 * (case.n - 1)})
        second = case.n <= 14
        for regime, k, t in samples(lo, hi):
            records.append(dict(pf_record(case, fam, t, regime, k, second), kind="pf"))
        print("%-22s t* in [%s..] %5.1fs" % (fam, ec.fmt_sci((lo + hi) / 2, 8), time.time() - t_start),
              flush=True)
    for name, drop in plan_kur:
        cd = data["cases"][name]
        if drop is not None and not connected_without(cd, drop):
            continue
        case = gm.Case(cd, drop=drop)
        fam = "kur:%s:%s" % (name, "base" if drop is None else "n1-%d" % drop)
        fsign = lambda s, c=case: 1 if np.linalg.eigvalsh(lp.to_f64(c.kuramoto_hessian(s)))[0] > 0 else -1
        lo, hi, slo, shi = locate(lambda s, c=case: kur_phys_pd(c, s), fsign, 1.0, 60.0, 237, 60)
        gens, loads = case.kron_partition()
        families.append({"family": fam, "kind": "kur", "case": name, "drop": drop,
                         "bracket": [frac_str(lo), frac_str(hi)], "sign_lo": slo, "sign_hi": shi,
                         "dim": case.n - 1, "gens": gens, "loads": loads})
        want_tube = case.n <= 30 or drop is None
        for regime, k, s in samples(lo, hi):
            records.append(dict(kur_record(case, fam, s, regime, k, gens, loads, want_tube), kind="kur"))
        print("%-22s s* in [%s..] %5.1fs" % (fam, ec.fmt_sci((lo + hi) / 2, 8), time.time() - t_start),
              flush=True)
    out = {"surface": 1, "env": lp.env_record(), "near_k": NEAR_K, "control_k": CTRL_K,
           "families": families, "records": records}
    with open(argv[1], "w") as fh:
        json.dump(out, fh, sort_keys=True, separators=(",", ":"))
        fh.write("\n")
    print("records", len(records), "families", len(families), "%.1fs" % (time.time() - t_start))


if __name__ == "__main__":
    main(sys.argv)
