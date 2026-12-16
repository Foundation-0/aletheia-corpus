"""Adversarial mutation suite for verify_exact.py (standard library, zero-float).

Each mutation tampers with one recorded fact (an exact sign, a LAPACK output, a
category label, a bracket, a certificate, a planted parameter or a summary count) on a
deep copy of the results, then calls the matching verifier routine. A mutation is
killed when the verifier raises. The suite passes only if every mutation is killed and
the untampered records verify.

usage: python3 -I -B test_mutations.py RESULTS_DIR
"""
import copy
import importlib.util
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))


def _load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + ".py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


V = _load("verify_exact")
ins, ec, gm = V.ins, V.ec, V.gm


def neg_hex(h):
    return h[1:] if h.startswith("-") else "-" + h


def ulp_hex(h):
    """Next binary64 value away from zero, as a hex string (exact integer arithmetic)."""
    x = ec.parse_hex_float(h)
    up = gm.round_binary64(x * (1 + ec.U64 * 3))
    sgn = "-" if up < 0 else ""
    q = abs(up)
    k = 0
    while q.denominator != 1:
        q *= 2
        k += 1
    return "%s0x%xp%+d" % (sgn, q.numerator, -k)


def first(rows, pred):
    for i, r in enumerate(rows):
        if pred(r):
            return i, r
    raise SystemExit("no target record for a mutation")


def main(argv):
    if len(argv) < 2:
        raise SystemExit(__doc__)
    rdir = argv[1]
    load = lambda n: json.load(open(os.path.join(rdir, n)))
    s1, s2, mo, gd = load("surface1.json"), load("surface2.json"), load("motifs.json"), load("guard.json")
    data = gm.load_cases(os.path.join(HERE, "data", "ieee_cases.json"))
    fams = {f["family"]: f for f in s1["families"]}
    cases = {k: ins.grid_case(data, f["case"], f["drop"]) for k, f in fams.items()}

    _, pfr = first(s1["records"], lambda r: r["kind"] == "pf" and r["cat_det"] == "A")
    _, kur = first(s1["records"], lambda r: r["kind"] == "kur" and r["cat_eigh"] == "A" and "sigma_lo" in r)
    _, kurc = first(s1["records"], lambda r: r["kind"] == "kur" and r["regime"] == "control")
    _, mot = first(mo["records"], lambda r: r["cat_eigh"] == "A")
    _, scr = first(s2["screens"], lambda r: r["cat"].get("chol") == "A")
    _, val = first(s2["validity"], lambda r: r["cat_eigh"] == "A")
    fam_pf = fams[pfr["family"]]

    def run_pf(r):
        V.verify_pf_record(cases[r["family"]], r, fams[r["family"]])

    def run_kur(r):
        V.verify_kur_record(cases[r["family"]], r, fams[r["family"]], True)

    def run_family(f):
        V.verify_family(f, data)

    def run_guard(g):
        V.verify_guard(g, s1, s2, mo, data)

    def m(obj, fn):
        o = copy.deepcopy(obj)
        fn(o)
        return o

    def first_row(g, cert):
        return next(r for r in g["rows"] if r["cert"] == cert)

    def bad_shift(g):
        row = first_row(g, "shift")
        lam = ec.parse_hex_float(row["lam"])
        s = gm.round_binary64(lam * 4)
        q, k = abs(s), 0
        while q.denominator != 1:
            q *= 2
            k += 1
        row["shift"] = "0x%xp%+d" % (q.numerator, -k)

    def bad_rayleigh(g):
        row = first_row(g, "rayleigh")
        row["vec"] = ["0x1p+0"] + ["0x0p+0"] * (len(row["vec"]) - 1)

    mutations = [
        ("pf exact det sign flipped", run_pf, m(pfr, lambda r: r.update(exact_det_sign=-r["exact_det_sign"]))),
        ("pf LAPACK det sign flipped", run_pf, m(pfr, lambda r: r["lapack"].update(det=neg_hex(r["lapack"]["det"])))),
        ("pf category A erased", run_pf, m(pfr, lambda r: r.update(cat_det=None))),
        ("pf faithful flag inverted", run_pf, m(pfr, lambda r: r.update(faithful=not r["faithful"]))),
        ("pf parameter moved", run_pf, m(pfr, lambda r: r.update(
            param=ins.frac_str(ins.parse_frac(r["param"]) + ins.Fraction(1, 2 ** 20))))),
        ("family bracket collapsed to one side", run_family, m(fam_pf, lambda f: f["bracket"].__setitem__(
            1, ins.frac_str(ins.parse_frac(f["bracket"][0]) + ins.Fraction(1, 2 ** 70))))),
        ("kur inertia altered", run_kur, m(kur, lambda r: r.update(
            exact_inertia=[r["exact_inertia"][0] - 1, r["exact_inertia"][1], r["exact_inertia"][2] + 1]))),
        ("kur dsyevd eigenvalue sign flipped", run_kur, m(kur, lambda r: r["lapack"].update(
            eigh_min=neg_hex(r["lapack"]["eigh_min"])))),
        ("kur Cholesky outcome toggled", run_kur, m(kurc, lambda r: r["lapack"].update(chol_ok=not r["lapack"]["chol_ok"]))),
        ("kur sigma_min upper bracket halved", run_kur, m(kur, lambda r: r.update(
            sigma_hi=ins.frac_str(ins.parse_frac(r["sigma_lo"]) / 2 if ins.parse_frac(r["sigma_lo"]) > 0
                                  else ins.parse_frac(r["sigma_hi"]) / 2 ** 40)))),
        ("kur sigma_min lower bracket raised", run_kur, m(kur, lambda r: r.update(
            sigma_lo=ins.frac_str(ins.parse_frac(r["sigma_hi"]) * 2), sigma_hi=ins.frac_str(ins.parse_frac(r["sigma_hi"]) * 4)))),
        ("motif weight moved one grid step", V.verify_motif, m(mot, lambda r: r.update(
            w=ins.frac_str(ins.parse_frac(r["w"]) + ins.MOTIF_GRID)))),
        ("motif analytic sign inverted", V.verify_motif, m(mot, lambda r: r.update(analytic_pd=-r["analytic_pd"]))),
        ("screen threshold moved one ulp", V.verify_screen, m(scr, lambda r: r.update(R2=ulp_hex(r["R2"])))),
        ("screen exact margin sign flipped", V.verify_screen, m(scr, lambda r: r["exact"].update(
            margin_sign=-r["exact"]["margin_sign"]))),
        ("screen Cholesky category erased", V.verify_screen, m(scr, lambda r: r["cat"].update(chol=None))),
        ("screen d2 altered", V.verify_screen, m(scr, lambda r: r["exact"].update(
            d2=ins.frac_str(ins.parse_frac(r["exact"]["d2"]) * (1 + ins.Fraction(1, 10 ** 30)))))),
        ("validity exact verdict flipped", V.verify_validity, m(val, lambda r: r.update(exact_pd=-r["exact_pd"]))),
        ("guard shift certificate overstated", run_guard, m(gd, bad_shift)),
        ("guard Rayleigh vector replaced", run_guard, m(gd, bad_rayleigh)),
        ("guard random-null count forged", run_guard, m(gd, lambda g: g["summary"].update(
            flips_surviving_random_null=g["summary"]["flips_surviving_random_null"] - 1))),
    ]
    killed = 0
    # sanity: untampered targets verify
    run_pf(pfr), run_kur(kur), run_kur(kurc), V.verify_motif(mot), V.verify_screen(scr), V.verify_validity(val)
    for name, fn, obj in mutations:
        try:
            fn(obj)
            print("SURVIVED  " + name)
        except (V.VerificationError, ec.OracleDisagreement, ZeroDivisionError):
            killed += 1
            print("killed    " + name)
    # certificate digest tamper, end to end through the CLI
    with tempfile.TemporaryDirectory() as td:
        cert = os.path.join(td, "cert.json")
        with open(cert, "w") as fh:
            json.dump({"verifier_summary_sha256": "0" * 64, "summary": {}, "files": {}}, fh)
        proc = subprocess.run([sys.executable, "-I", "-B", os.path.join(HERE, "verify_exact.py"), rdir, cert, "--fast"],
                              capture_output=True, text=True)
        total = len(mutations) + 1
        if proc.returncode != 0 and "certificate summary digest mismatch" in proc.stdout:
            killed += 1
            print("killed    certificate digest forged")
        else:
            print("SURVIVED  certificate digest forged")
    print("MUTATIONS_KILLED=%d/%d" % (killed, total))
    if killed != total:
        sys.exit(1)


if __name__ == "__main__":
    main(sys.argv)
