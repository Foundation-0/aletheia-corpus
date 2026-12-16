"""Standalone zero-float verifier for the Vector 4 binary64 cliff atlas.

Standard library only: no float literal, no float() call, no math module, no NumPy,
no SciPy. For every recorded instance it
  * rebuilds the exact matrix from its parameters (instances.py, grid_model.py) and
    rounds it to binary64 with an integer round-to-nearest-even;
  * recomputes the exact verdict with independent exact oracles (integer Bareiss and
    Fraction elimination for determinants; Jacobi minors, Fraction LDL^T and, for
    small n, Faddeev-LeVerrier + Descartes for inertia);
  * re-derives the Category A / Category B label from the recorded LAPACK output
    (binary64 values stored as hex strings, parsed exactly);
  * rechecks every exact boundary bracket, sigma_min bracket and guard certificate;
  * evaluates the preregistered matched-null gates.
It exits non-zero on the first inconsistency and prints a JSON summary whose SHA-256
is compared against VECTOR4_WILKINSON_CERT.json when that file is given.

usage: python3 -I -B verify_exact.py RESULTS_DIR [CERT.json] [--fast]
"""
import hashlib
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


ins = _load("instances")
ec = ins.ec
gm = ins.gm
U = ec.U64
pf = ins.parse_frac
hx = ec.parse_hex_float


class VerificationError(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise VerificationError(msg)


def classify(exact_flag, float_flag, err, warn):
    if err is not None or warn:
        return None if float_flag == exact_flag else "B"
    return None if float_flag == exact_flag else "A"


def hsign(h):
    return None if h is None else ec.sign(hx(h))


def check_bracket(M, lo_s, hi_s, f2_s, where):
    lo, hi = pf(lo_s), pf(hi_s)
    need(ec.frob2(M) == pf(f2_s), where + ": Frobenius norm")
    if hi == 0:
        need(ec.inertia_fast(M)[1] > 0, where + ": claimed singular")
        return lo, hi
    need(lo < hi, where + ": empty bracket")
    if lo > 0:
        need(ec.count_open_band(M, lo) == 0, where + ": sigma_min below lower bracket")
    need(ec.count_open_band(M, hi) >= 1, where + ": sigma_min above upper bracket")
    return lo, hi


# --------------------------------------------------------------------------
# Surface 1
# --------------------------------------------------------------------------
def pf_phys_sign(case, t):
    return ec.sign(ec.det_bareiss(ec.to_int_rows(case.pf_jacobian(t))))


def kur_phys_pd(case, s):
    p, z, n = ec.inertia_fast(case.kuramoto_hessian(s))
    return 1 if (z == 0 and n == 0) else -1


def verify_family(fam, data):
    case = ins.grid_case(data, fam["case"], fam["drop"])
    lo, hi = pf(fam["bracket"][0]), pf(fam["bracket"][1])
    need(Fraction(0) < hi - lo <= Fraction(1, 2 ** 60), fam["family"] + ": bracket width")
    phys = pf_phys_sign if fam["kind"] == "pf" else kur_phys_pd
    slo, shi = phys(case, lo), phys(case, hi)
    need(slo == fam["sign_lo"] and shi == fam["sign_hi"] and slo != shi,
         fam["family"] + ": boundary bracket does not straddle a sign change")
    return case


def verify_pf_record(case, r, fam):
    t = pf(r["param"])
    J, Jd = ins.pf_matrix(case, t)
    need(ec.binary64_digest(Jd) == r["mat_sha256"], "pf matrix digest")
    sx = ec.det_sign(Jd, second_oracle=fam["dim"] <= 26)
    need(sx == r["exact_det_sign"], "pf exact det sign")
    L = r["lapack"]
    need(classify(sx, hsign(L["det"]), L["det_err"], L["det_warn"]) == r["cat_det"], "pf det category")
    need(classify(sx, L["lu_sign"], L["lu_err"], L["lu_warn"]) == r["cat_lu"], "pf lu category")
    if r["cat_det"] or r["cat_lu"]:
        ps = pf_phys_sign(case, t)
        need(ps == r["phys_det_sign"] and (ps == sx) == r["faithful"], "pf faithful flag")
    else:
        need("faithful" not in r, "pf faithful flag on agreeing record")


def verify_kur_record(case, r, fam, haynsworth):
    s = pf(r["param"])
    H, Hd = ins.kur_matrix(case, s)
    need(ec.binary64_digest(Hd) == r["mat_sha256"], "kur matrix digest")
    In = ec.inertia(Hd)
    need(list(In) == r["exact_inertia"], "kur inertia")
    pd = 1 if (In[1] == 0 and In[2] == 0) else -1
    need(pd == r["exact_pd"], "kur pd flag")
    dsign = 0 if In[1] else (-1 if In[2] % 2 else 1)
    L, K = r["lapack"], r["kron"]
    lam = hsign(L["eigh_min"])
    eig_flag = None if lam is None else (1 if lam > 0 else -1)
    need(classify(pd, eig_flag, L["eigh_err"], L["eigh_warn"]) == r["cat_eigh"], "kur eigh category")
    chol_cat = None if (1 if L["chol_ok"] else -1) == pd else ("A" if L["chol_ok"] else "B")
    need(chol_cat == r["cat_chol"], "kur chol category")
    need(classify(dsign, hsign(L["det"]), L["det_err"], L["det_warn"]) == r["cat_det"], "kur det category")
    kf = None
    if K.get("kron_S_min") is not None:
        kf = 1 if (hx(K["kron_S_min"]) > 0 and hx(K["kron_Aee_min"]) > 0) else -1
    need(classify(pd, kf, K.get("kron_err"), K.get("kron_warn")) == r["cat_kron"], "kur kron category")
    if haynsworth and "haynsworth_ok" in r:
        gens, loads = fam["gens"], fam["loads"]
        In_ee = ec.inertia_fast(gm.submatrix(Hd, loads, loads))
        need(list(In_ee) == r["kron_Aee_inertia"], "kron block inertia")
        In_S = ec.inertia_fast(gm.kron_reduce(Hd, gens, loads))
        need([a + b for a, b in zip(In_ee, In_S)] == list(In) and r["haynsworth_ok"], "Haynsworth additivity")
    tube = None
    if "sigma_lo" in r:
        tube = check_bracket(Hd, r["sigma_lo"], r["sigma_hi"], r["frob2"], "kur bracket")
    if any(r[c] for c in ("cat_eigh", "cat_chol", "cat_det", "cat_kron")):
        pp = kur_phys_pd(case, s)
        need(pp == r["phys_pd"] and (pp == pd) == r["faithful"], "kur faithful flag")
    return tube


# --------------------------------------------------------------------------
# motifs and Surface 2
# --------------------------------------------------------------------------
def verify_motif(r):
    _, _, wstar = ins.motif_setup(r["motif"], r["n"])
    need(ins.frac_str(wstar) == r["wstar"], "motif effective-resistance threshold")
    w = ins.motif_weight(wstar, r["p"], r["j"])
    need(ins.frac_str(w) == r["w"], "motif weight")
    L, _ = ins.motif_matrix(r["motif"], r["n"], w)
    need(all(ec.is_binary64(x) for row in L for x in row), "motif matrix not binary64")
    need(ec.binary64_digest(L) == r["mat_sha256"], "motif matrix digest")
    In = ec.inertia(L, third_oracle_max_n=16)
    pd = 1 if In == (r["n"] - 1, 0, 0) else -1
    analytic = 1 if w < wstar else -1
    need(list(In) == r["exact_inertia"] and pd == r["exact_pd"], "motif inertia")
    need(analytic == r["analytic_pd"] and analytic == pd, "Zelazo-Buerger sign")
    Lp = r["lapack"]
    lam = hsign(Lp["eigh_min"])
    eig_flag = None if lam is None else (1 if lam > 0 else -1)
    if eig_flag == pd:
        ce = None
    else:
        ce = "B" if (Lp["eigh_err"] or Lp["eigh_warn"]) else "A"
    need(ce == r["cat_eigh"], "motif eigh category")
    cc = None if (1 if Lp["chol_ok"] else -1) == pd else ("A" if Lp["chol_ok"] else "B")
    need(cc == r["cat_chol"], "motif chol category")
    return check_bracket(L, r["sigma_lo"], r["sigma_hi"], r["frob2"], "motif bracket")


def verify_screen(r):
    aniso = r["aniso"] if r["aniso"] == "well" else int(r["aniso"])
    C, rv, Cd, rdd, R2d = ins.screen_data(aniso, pf(r["m"]), r["frame"], r["geom"], pf(r["eta"]))
    need(hx(r["R2"]) == R2d, "screen R2")
    need(ec.binary64_digest(Cd + [rdd] + [[R2d]]) == r["data_sha256"], "screen data digest")
    In = ec.inertia(Cd, third_oracle_max_n=3)
    ex = r["exact"]
    need(list(In) == ex["inertia"], "screen covariance inertia")
    if In != (3, 0, 0):
        need("skipped" in r, "screen skip flag")
        return None
    x = [row[0] for row in gm.solve_exact(Cd, [[v] for v in rdd])]
    d2 = ins.dot(rdd, x)
    margin = R2d - d2
    need(pf(ex["d2"]) == d2 and ex["margin_sign"] == ec.sign(margin), "screen d2 / margin")
    Bm = ins.bordered(Cd, rdd, R2d)
    # Schur complement identity det[[C, r], [r^T, R2]] = det(C) (R2 - d2), by two oracles
    detB, detC = ec.det_fraction_lu(Bm), ec.det_fraction_lu(Cd)
    need(detB == detC * margin and ec.det_sign(Bm) == ec.sign(margin) and ex["bordered_identity"],
         "bordered determinant identity")
    xx = ins.dot(x, x)
    need(pf(ex["x_norm2"]) == xx, "screen ||x||^2")
    Cinv_x = [row[0] for row in gm.solve_exact(Cd, [[v] for v in x])]
    q = ins.dot(x, Cinv_x) / xx
    need(pf(ex["q"]) == q, "screen q")
    # exact Sherman-Morrison attained tube at alpha = u ||C||_F-free dyadic step 2^-30 (identity check)
    alpha = Fraction(1, 2 ** 30)
    Cm = [[Cd[i][j] - alpha * x[i] * x[j] / xx for j in range(3)] for i in range(3)]
    y = [row[0] for row in gm.solve_exact(Cm, [[v] for v in rdd])]
    need(ins.dot(rdd, y) - d2 == alpha * xx / (1 - alpha * q), "Sherman-Morrison tube identity")
    f2 = ec.frob2(Cd)
    need(pf(ex["frob2"]) == f2, "screen frob2")
    need(pf(ex["tube_coord_sq"]) == margin * margin / (U ** 2 * f2 * xx * xx), "normwise tube coordinate")
    scaled = 3 * sum(Cd[i][i] * x[i] * x[i] for i in range(3))
    need(pf(ex["scaled_tube_coord_sq"]) == margin * margin / (U ** 2 * scaled * scaled), "scaled tube coordinate")
    blo, bhi = check_bracket(Bm, ex["bord_sigma_lo"], ex["bord_sigma_hi"], ex["bord_frob2"], "bordered bracket")
    inside = 1 if margin >= 0 else -1
    Lp, Pb = r["lapack"], r["bordered"]
    cats = {}
    for path in ("chol", "cho", "solve", "eig"):
        v = Lp[path + "_d2"]
        fl = None if v is None else (1 if hx(v) <= R2d else -1)
        cats[path] = classify(inside, fl, Lp[path + "_err"], Lp[path + "_warn"])
    bs = None if Pb["det"] is None else (1 if hx(Pb["det"]) >= 0 else -1)
    cats["bordered_det"] = classify(inside, bs, Pb["det_err"], Pb["det_warn"])
    need(cats == r["cat"], "screen categories")
    if any(cats.values()):
        xe = [row[0] for row in gm.solve_exact(C, [[v] for v in rv])]
        ph = 1 if R2d - ins.dot(rv, xe) >= 0 else -1
        need(ph == r["phys_inside"] and (ph == inside) == r["faithful"], "screen faithful flag")
    return blo, bhi, pf(ex["bord_frob2"])


def verify_validity(r):
    C, Cd = ins.validity_matrix(r["quat"], pf(r["rho"]), r["sign"])
    need(ec.binary64_digest(Cd) == r["mat_sha256"], "validity matrix digest")
    In = ec.inertia(Cd, third_oracle_max_n=3)
    pd = 1 if In == (3, 0, 0) else -1
    need(list(In) == r["exact_inertia"] and pd == r["exact_pd"], "validity inertia")
    phys = ec.inertia(C, third_oracle_max_n=3)
    phys_pd = 1 if phys == (3, 0, 0) else -1
    need(phys_pd == r["phys_pd"] == (1 if r["sign"] > 0 else -1) and (phys_pd == pd) == r["faithful"],
         "validity faithful flag")
    Lp = r["lapack"]
    lam = hsign(Lp["eigh_min"])
    eig_flag = None if lam is None else (1 if lam > 0 else -1)
    need(classify(pd, eig_flag, Lp["eigh_err"], Lp["eigh_warn"]) == r["cat_eigh"], "validity eigh category")
    cc = None if (1 if Lp["chol_ok"] else -1) == pd else ("A" if Lp["chol_ok"] else "B")
    need(cc == r["cat_chol"], "validity chol category")
    return check_bracket(Cd, r["sigma_lo"], r["sigma_hi"], r["frob2"], "validity bracket")


# --------------------------------------------------------------------------
# guard certificates
# --------------------------------------------------------------------------
def guard_matrix(iid, s1, s2, mo, data, fams):
    kind, _, k = iid.partition(":")
    k = int(k)
    if kind == "s1":
        r = s1["records"][k]
        f = fams[r["family"]]
        return ins.kur_matrix(ins.grid_case(data, f["case"], f["drop"]), pf(r["param"]))[1], r["exact_pd"]
    if kind == "mo":
        r = mo["records"][k]
        return ins.motif_matrix(r["motif"], r["n"], pf(r["w"]))[0], r["exact_pd"]
    if kind == "va":
        r = s2["validity"][k]
        return ins.validity_matrix(r["quat"], pf(r["rho"]), r["sign"])[1], r["exact_pd"]
    raise VerificationError("unknown guard id " + iid)


def verify_guard(g, s1, s2, mo, data):
    fams = {f["family"]: f for f in s1["families"]}
    rows = g["rows"]
    for row in rows:
        M, exact_pd = guard_matrix(row["id"], s1, s2, mo, data, fams)
        need(row["exact_pd"] == exact_pd, "guard exact flag")
        n = len(M)
        lam = hx(row["lam"])
        need(row["float_flip"] == ((1 if lam > 0 else -1) != exact_pd), "guard flip flag")
        if row["cert"] == "shift":
            s = hx(row["shift"])
            need(Fraction(0) < s and ec.inertia_fast(ec.shifted(M, s)) == (n, 0, 0),
                 "shift certificate fails")
            need(row["verdict"] == 1 == exact_pd, "shift certificate verdict")
        elif row["cert"] == "rayleigh":
            v = [hx(h) for h in row["vec"]]
            need(ins.dot(v, ins.matvec(M, v)) < 0, "Rayleigh certificate fails")
            need(row["verdict"] == -1 == exact_pd, "Rayleigh certificate verdict")
        else:
            need(row["cert"] == "escalated", "unknown certificate")
            In = ec.inertia_fast(M)
            need(row["verdict"] == (1 if In == (n, 0, 0) else -1) == exact_pd, "escalated verdict")
    flips = [r for r in rows if r["float_flip"]]
    esc = [i for i, r in enumerate(rows) if r["cert"] == "escalated"]
    summ = g["summary"]
    chosen = ins.null_choice(len(rows), len(esc), summ["null_seed"])
    recount = {"instances": len(rows), "float_flips": len(flips), "escalated": len(esc),
               "certified_shift": sum(r["cert"] == "shift" for r in rows),
               "certified_rayleigh": sum(r["cert"] == "rayleigh" for r in rows),
               "flips_escalated": sum(1 for r in flips if r["cert"] == "escalated"),
               "flips_surviving_guard": sum(1 for r in rows if r["verdict"] != r["exact_pd"]),
               "flips_surviving_random_null": sum(1 for i, r in enumerate(rows)
                                                  if r["float_flip"] and i not in chosen),
               "null_seed": summ["null_seed"]}
    need(recount == summ, "guard summary mismatch")
    return recount


# --------------------------------------------------------------------------
# aggregation
# --------------------------------------------------------------------------
def fmt_sqrt(x, digits=3):
    """Decimal string of sqrt(x) for a Fraction x >= 0 (integers only)."""
    if x == 0:
        return "0"
    k = 0
    while x * Fraction(100) ** k < 10 ** (2 * digits):
        k += 1
    while x * Fraction(100) ** k >= 10 ** (2 * digits + 2):
        k -= 1
    scaled = x * Fraction(100) ** k
    root = ins.isqrt(scaled.numerator // scaled.denominator)
    return ec.fmt_sci(Fraction(root, 10 ** k), digits)


def tube_stats(items):
    """items: (lo, hi, frob2, flipped). Returns max tau_hi among flips, min tau_lo among
    non-flips, with tau = sigma_min / (u ||M||_F)."""
    fl = [hi * hi / (U * U * f2) for lo, hi, f2, f in items if f]
    nf = [lo * lo / (U * U * f2) for lo, hi, f2, f in items if not f]
    inside = [f for lo, hi, f2, f in items if hi * hi < U * U * f2]        # tau < 1 certainly
    outside = [f for lo, hi, f2, f in items if lo * lo >= U * U * f2]      # tau >= 1 certainly
    return {"flips": len(fl), "nonflips": len(nf),
            "inside_tau_lt_1": len(inside), "inside_flips": sum(inside),
            "outside_tau_ge_1": len(outside), "outside_flips": sum(outside),
            "max_tau_over_flips": fmt_sqrt(max(fl)) if fl else None,
            "max_tau_over_flips_sq": ins.frac_str(max(fl)) if fl else None}


def main(argv):
    if len(argv) < 2:
        raise SystemExit(__doc__)
    rdir = argv[1]
    cert_path = argv[2] if len(argv) > 2 and not argv[2].startswith("--") else None
    fast = "--fast" in argv
    load = lambda n: json.load(open(os.path.join(rdir, n)))
    s1, s2, mo, gd = load("surface1.json"), load("surface2.json"), load("motifs.json"), load("guard.json")
    data = gm.load_cases(os.path.join(HERE, "data", "ieee_cases.json"))

    # ---- Surface 1
    fams = {}
    for fam in s1["families"]:
        fams[fam["family"]] = (fam, verify_family(fam, data))
    cnt = {}
    tube_items = []
    sym_gate = []  # (delta_lo2, delta_hi2, disagree_any, silent_flip)

    def bump(key):
        cnt[key] = cnt.get(key, 0) + 1

    for r in s1["records"]:
        fam, case = fams[r["family"]]
        if r["kind"] == "pf":
            verify_pf_record(case, r, fam)
            for c in ("cat_det", "cat_lu"):
                if r[c]:
                    bump("s1_pf_%s_%s" % (c[4:], r[c]))
            if r["cat_det"] == "A" or r["cat_lu"] == "A":
                bump("s1_pf_witness")
                if r["faithful"]:
                    bump("s1_pf_witness_faithful")
            bump("s1_pf_records")
            if r["regime"] == "control" and (r["cat_det"] or r["cat_lu"]):
                bump("s1_pf_control_disagree")
        else:
            haynsworth = (not fast) or fam["dim"] <= 29
            tube = verify_kur_record(case, r, fam, haynsworth)
            cats = [r[c] for c in ("cat_eigh", "cat_chol", "cat_det", "cat_kron")]
            for c in ("cat_eigh", "cat_chol", "cat_det", "cat_kron"):
                if r[c]:
                    bump("s1_kur_%s_%s" % (c[4:], r[c]))
            silent = "A" in cats
            if silent:
                bump("s1_kur_witness")
                if r["faithful"]:
                    bump("s1_kur_witness_faithful")
            bump("s1_kur_records")
            if "haynsworth_ok" in r:
                bump("s1_kur_haynsworth_ok")
            if tube is not None:
                lo, hi = tube
                f2 = pf(r["frob2"])
                tube_items.append(("kur", lo, hi, f2, r["cat_eigh"] == "A"))
                sym_gate.append((lo * lo / f2, hi * hi / f2, any(cats), silent))
    # ---- motifs
    for r in mo["records"]:
        lo, hi = verify_motif(r)
        f2 = pf(r["frob2"])
        cats = [r["cat_eigh"], r["cat_chol"]]
        for c in ("cat_eigh", "cat_chol"):
            if r[c]:
                bump("motif_%s_%s" % (c[4:], r[c]))
        bump("motif_records")
        bump("motif_analytic_match")
        tube_items.append(("motif", lo, hi, f2, r["cat_eigh"] == "A"))
        sym_gate.append((lo * lo / f2, hi * hi / f2, any(cats), "A" in cats))
    # ---- Surface 2
    screen_tube = {"rtn": [], "eci": []}
    for r in s2["screens"]:
        res = verify_screen(r)
        bump("s2_screen_records")
        if res is None:
            bump("s2_screen_skipped")
            continue
        cats = r["cat"]
        for path, c in sorted(cats.items()):
            if c:
                bump("s2_%s_%s" % (path, c))
        if "A" in cats.values():
            bump("s2_screen_witness_" + r["frame"])
            if r["faithful"]:
                bump("s2_screen_witness_faithful")
        if cats["chol"] == "A":
            screen_tube[r["frame"]].append((pf(r["exact"]["tube_coord_sq"]), pf(r["exact"]["scaled_tube_coord_sq"])))
        blo, bhi, bf2 = res
        sym_gate.append((blo * blo / bf2, bhi * bhi / bf2, any(cats.values()), "A" in cats.values()))
    for r in s2["validity"]:
        lo, hi = verify_validity(r)
        f2 = pf(r["frob2"])
        cats = [r["cat_eigh"], r["cat_chol"]]
        for c in ("cat_eigh", "cat_chol"):
            if r[c]:
                bump("s2_validity_%s_%s" % (c[4:], r[c]))
        bump("s2_validity_records")
        tube_items.append(("validity", lo, hi, f2, r["cat_eigh"] == "A"))
        sym_gate.append((lo * lo / f2, hi * hi / f2, any(cats), "A" in cats))
    # ---- guard
    guard = verify_guard(gd, s1, s2, mo, data)

    # ---- preregistered matched-null gates (spectral margin delta = sigma_min / ||M||_F)
    near = [g for g in sym_gate if g[1] <= Fraction(1, 10 ** 24)]
    ctrl = [g for g in sym_gate if g[0] >= Fraction(1, 10 ** 8)]
    near_flips = sum(1 for g in near if g[3])
    ctrl_disagree = sum(1 for g in ctrl if g[2])
    gates = {"near_instances_delta_le_1e-12": len(near), "near_silent_flips": near_flips,
             "near_flip_rate_ge_5pct": 20 * near_flips >= len(near) and len(near) > 0,
             "control_instances_delta_ge_1e-4": len(ctrl), "control_disagreements": ctrl_disagree,
             "control_zero_false_positive": ctrl_disagree == 0 and len(ctrl) > 0,
             "planted_recovery_motifs": "%d/%d" % (cnt.get("motif_analytic_match", 0), len(mo["records"]))}
    need(gates["near_flip_rate_ge_5pct"] and gates["control_zero_false_positive"], "matched-null gate failed")

    tubes = {}
    for kind in ("kur", "motif", "validity"):
        tubes[kind] = tube_stats([(lo, hi, f2, f) for k, lo, hi, f2, f in tube_items if k == kind])
    for frame in ("rtn", "eci"):
        items = screen_tube[frame]
        tubes["screen_chol_" + frame] = {
            "flips": len(items),
            "max_normwise_coord_over_flips": fmt_sqrt(max(a for a, b in items)) if items else None,
            "max_scaled_coord_over_flips": fmt_sqrt(max(b for a, b in items)) if items else None}
    summary = {"counts": dict(sorted(cnt.items())), "gates": gates, "guard": guard, "tubes": tubes,
               "families": len(s1["families"])}
    blob = json.dumps(summary, sort_keys=True, separators=(",", ":")).encode()
    digest = hashlib.sha256(blob).hexdigest()
    print(json.dumps(summary, sort_keys=True, indent=1))
    print("SUMMARY_SHA256=" + digest)
    if cert_path:
        cert = json.load(open(cert_path))
        need(cert.get("verifier_summary_sha256") == digest, "certificate summary digest mismatch")
        need(cert.get("summary") == summary, "certificate summary content mismatch")
        for rel, want in sorted(cert.get("files", {}).items()):
            path = os.path.join(os.path.dirname(os.path.abspath(cert_path)), rel)
            got = hashlib.sha256(open(path, "rb").read()).hexdigest()
            need(got == want, "file digest mismatch: " + rel)
        print("CERT_OK")
    print("VERIFY_PASS")


if __name__ == "__main__":
    try:
        main(sys.argv)
    except (VerificationError, ec.OracleDisagreement) as exc:
        print("VERIFY_FAIL: %s" % exc)
        sys.exit(1)
