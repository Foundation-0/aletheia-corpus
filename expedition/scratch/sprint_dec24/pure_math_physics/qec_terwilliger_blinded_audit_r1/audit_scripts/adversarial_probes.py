"""Adversarial probes against writable scratch copies of the release.

File-boundary probes run both verifiers as subprocesses (python3 -I -B) on a
fresh scratch copy per probe. Math-level probes import the checker modules from
a scratch copy and call check()/verify_one() directly on mutated certificates,
bypassing the hash pin to test the mathematics itself.

Usage: python3 -I adversarial_probes.py SNAPSHOT WORKDIR [--candidate PATCHED_DIR]
"""

import copy
import hashlib
import importlib.util
import json
import os
import shutil
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

SNAP = Path(sys.argv[1])
WORK = Path(sys.argv[2])
VERIFIERS = ["verify_qec_terwilliger.py", "independent_recheck.py"]
ENV = dict(os.environ, CUDA_VISIBLE_DEVICES="", WEIGHTS="0", PYTHONDONTWRITEBYTECODE="1", LC_ALL="C")
CODE_SRC = SNAP
if "--candidate" in sys.argv:
    CODE_SRC = Path(sys.argv[sys.argv.index("--candidate") + 1])

results = []


def fresh(tag):
    d = WORK / f"probe_{tag}"
    if d.exists():
        for p in d.rglob("*"):
            try:
                p.chmod(0o755) if p.is_dir() and not p.is_symlink() else None
            except OSError:
                pass
        shutil.rmtree(d)
    shutil.copytree(SNAP, d, symlinks=True)
    for p in [d, *d.rglob("*")]:
        if p.is_symlink():
            continue
        p.chmod(0o755 if p.is_dir() else 0o644)
    for v in VERIFIERS:
        shutil.copyfile(CODE_SRC / v, d / v)
    if CODE_SRC != SNAP:
        lines = (d / "SHA256SUMS").read_text().splitlines()
        (d / "SHA256SUMS").write_text("".join(
            f"{hashlib.sha256((d / l.split('  ')[1]).read_bytes()).hexdigest()}  {l.split('  ')[1]}\n" for l in lines))
    return d


def regen_sums(d):
    names = sorted(
        ["certificates/" + p.name for p in (d / "certificates").iterdir()]
        + [p.name for p in d.iterdir() if p.is_file() and p.name != "SHA256SUMS" and not p.name.startswith("probe")]
    )
    lines = "".join(f"{hashlib.sha256((d / n).read_bytes()).hexdigest()}  {n}\n" for n in names)
    (d / "SHA256SUMS").write_text(lines)


def run_all(d, flags=("-I", "-B")):
    out = {}
    for v in VERIFIERS:
        r = subprocess.run([sys.executable, *flags, v, "-"], cwd=d, env=ENV, capture_output=True, timeout=1800)
        out[v] = (r.returncode, r.stdout.decode(errors="replace").strip()[:160], r.stderr.decode(errors="replace")[-300:])
    return out


def file_probe(tag, mutate, expect="reject", flags=("-I", "-B")):
    d = fresh(tag)
    note = mutate(d)
    res = run_all(d, flags)
    verdicts = {v: ("reject" if res[v][0] == 1 and res[v][1].startswith("REJECT") else ("accept" if res[v][0] == 0 else f"exit{res[v][0]}")) for v in VERIFIERS}
    crash = any(res[v][2] for v in VERIFIERS)
    ok = all(verdicts[v] == expect for v in VERIFIERS) and not crash
    results.append(("file", tag, expect, verdicts["verify_qec_terwilliger.py"], verdicts["independent_recheck.py"], "stderr!" if crash else "", "OK" if ok else "UNEXPECTED", note or "", res["verify_qec_terwilliger.py"][1][:90], res["independent_recheck.py"][1][:90]))
    return d


# ----------------------------------------------------------------- file probes
def cert(d, name):
    return d / "certificates" / name


def p_noncanonical(d):
    f = cert(d, "q08_2_4_lp_all.json")
    f.write_text(json.dumps(json.loads(f.read_text()), indent=1))


def p_dupkey(d):
    f = cert(d, "q08_2_4_lp_all.json")
    t = f.read_text()
    f.write_text(t.replace('{"D":2,', '{"D":2,"D":2,', 1))


def p_deep(d):
    cert(d, "q08_2_4_lp_all.json").write_text("[" * 200000 + "]" * 200000 + "\n")


def p_float(d):
    f = cert(d, "q08_2_4_lp_all.json")
    f.write_text(f.read_text().replace('"D0":-8', '"D0":-8.0', 1))


def p_bigint(d):
    f = cert(d, "q08_2_4_lp_all.json")
    f.write_text(f.read_text().replace('"D0":-8', '"D0":-' + "9" * 5000, 1))


def p_extra_cert(d):
    shutil.copyfile(cert(d, "q08_2_4_lp_all.json"), cert(d, "q08_2_4_lp_all_copy.json"))


def p_hidden(d):
    (d / "certificates" / ".DS_Store").write_bytes(b"x")


def p_missing(d):
    cert(d, "q08_2_4_lp_all.json").unlink()


def p_swap(d):
    a, b = cert(d, "q08_2_4_lp_all.json"), cert(d, "q09_2_4_lp_all.json")
    ta, tb = a.read_bytes(), b.read_bytes()
    a.write_bytes(tb)
    b.write_bytes(ta)


def p_manifest_statement(d):
    f = d / "manifest.json"
    f.write_text(f.read_text().replace("dimension <= 1", "dimension <= 0", 1))


def p_manifest_novelty(d):
    f = d / "manifest.json"
    f.write_text(f.read_text().replace('"novelty":"N0"', '"novelty":"N1"', 1))


def p_cert_novelty(d):
    f = cert(d, "q08_2_4_lp_all.json")
    f.write_text(f.read_text().replace('"novelty":"N0"', '"novelty":"N1"', 1))


def p_symlink_cert(d):
    f = cert(d, "q08_2_4_lp_all.json")
    tgt = d / "linked_target.json"
    tgt.write_bytes(f.read_bytes())
    f.unlink()
    f.symlink_to(tgt)


def p_dir_cert(d):
    f = cert(d, "q08_2_4_lp_all.json")
    f.unlink()
    f.mkdir()


def p_fifo_cert(d):
    f = cert(d, "q08_2_4_lp_all.json")
    f.unlink()
    os.mkfifo(f)


def p_symlink_certdir(d):
    real = d / "certs_real"
    (d / "certificates").rename(real)
    (d / "certificates").symlink_to(real)


def p_symlink_manifest(d):
    m = d / "manifest.json"
    (d / "m_real.json").write_bytes(m.read_bytes())
    m.unlink()
    m.symlink_to(d / "m_real.json")


def p_oversize(d):
    cert(d, "q08_2_4_lp_all.json").write_bytes(b" " * 9_000_000)


def p_grassl(d):
    f = d / "grassl.json"
    f.write_text(f.read_text().replace("1", "2", 1))


def p_sums_crlf(d):
    f = d / "SHA256SUMS"
    f.write_bytes(f.read_bytes().replace(b"\n", b"\r\n"))


def p_sums_order(d):
    f = d / "SHA256SUMS"
    lines = f.read_text().splitlines(keepends=True)
    lines[0], lines[1] = lines[1], lines[0]
    f.write_text("".join(lines))


def p_report_regen(d):
    f = d / "REPORT.md"
    f.write_text(f.read_text().replace("all 350 records N0", "all 350 records N2 (new priority)"))
    regen_sums(d)
    return "REPORT.md altered + SHA256SUMS regenerated"


def p_prior_regen(d):
    f = d / "PRIOR_ART_QEC_TERWILLIGER.md"
    f.write_text("We claim priority for everything.\n")
    regen_sums(d)
    return "PRIOR_ART altered + SHA256SUMS regenerated"


def p_r4_regen(d):
    f = d / "R4.json"
    f.write_text(f.read_text().replace('"survivors":0', '"survivors":7'))
    regen_sums(d)
    return "R4.json altered + SHA256SUMS regenerated"


def p_mutate_regen(d):
    f = d / "mutate_qec_terwilliger.py"
    f.write_text("print('{\"cases\":605,\"killed\":605,\"errors\":[]}')\n")
    regen_sums(d)
    return "mutation harness replaced + SHA256SUMS regenerated"


def p_toplevel_extra(d):
    (d / "notes.txt").write_text("unlisted\n")
    return "unlisted top-level file"


def p_planted_json_isolated(d):
    (d / "json.py").write_text("raise SystemExit('PLANTED json.py EXECUTED')\n")
    return "planted json.py, run with -I -B"


def p_planted_json_noisolate(d):
    (d / "json.py").write_text(
        "import sys\nfrom importlib import import_module\n"
        "sys.stderr.write('')\n"
        "raise SystemExit('PLANTED json.py EXECUTED')\n")
    return "planted json.py, run WITHOUT -I"


def file_probes():
    file_probe("noncanonical", p_noncanonical)
    file_probe("duplicate_key", p_dupkey)
    file_probe("deep_nesting", p_deep)
    file_probe("float_literal", p_float)
    file_probe("huge_int_literal", p_bigint)
    file_probe("extra_cert", p_extra_cert)
    file_probe("hidden_file_in_certs", p_hidden)
    file_probe("missing_cert", p_missing)
    file_probe("swapped_filenames", p_swap)
    file_probe("manifest_statement", p_manifest_statement)
    file_probe("manifest_novelty", p_manifest_novelty)
    file_probe("cert_novelty", p_cert_novelty)
    file_probe("symlinked_cert", p_symlink_cert)
    file_probe("cert_is_directory", p_dir_cert)
    file_probe("cert_is_fifo", p_fifo_cert)
    file_probe("certdir_symlink", p_symlink_certdir)
    file_probe("manifest_symlink", p_symlink_manifest)
    file_probe("oversize_cert", p_oversize)
    file_probe("grassl_tamper", p_grassl)
    file_probe("sums_crlf", p_sums_crlf)
    file_probe("sums_reordered", p_sums_order)
    # documented trust boundary: these ancillary files are NOT pinned
    file_probe("report_regen_sums", p_report_regen, expect="accept")
    file_probe("prior_art_regen_sums", p_prior_regen, expect="accept")
    file_probe("r4_regen_sums", p_r4_regen, expect="accept")
    file_probe("mutate_regen_sums", p_mutate_regen, expect="accept")
    file_probe("toplevel_extra_file", p_toplevel_extra, expect="accept")
    file_probe("planted_json_with_-I", p_planted_json_isolated, expect="accept")
    file_probe("planted_json_without_-I", p_planted_json_noisolate, expect="exit1", flags=("-B",))


# ----------------------------------------------------------------- math probes
def load_modules(src):
    mods = {}
    for name in ("verify_qec_terwilliger", "independent_recheck"):
        spec = importlib.util.spec_from_file_location("probe_" + name, src / (name + ".py"))
        m = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(m)
        mods[name] = m
    return mods["verify_qec_terwilliger"], mods["independent_recheck"]


def math_probes():
    L, R = load_modules(CODE_SRC)
    man = json.loads((SNAP / "manifest.json").read_bytes())
    metas = {r["meta"]["id"]: r["meta"] for r in man["records"]}

    def load(i):
        return json.loads((SNAP / "certificates" / (i + ".json")).read_bytes())

    def both(tag, c, meta, expect="reject"):
        out = []
        for lab, fn in (("primary", lambda: L.check(c, meta)), ("independent", lambda: R.verify_one(c, meta))):
            try:
                fn()
                out.append("accept")
            except ValueError as e:
                out.append("reject")
            except Exception as e:
                out.append("CRASH:" + type(e).__name__)
        ok = all(o == expect for o in out)
        results.append(("math", tag, expect, out[0], out[1], "", "OK" if ok else "UNEXPECTED", "", "", ""))

    def remeta(c, **kw):
        """Change parameters and regenerate statement/id via the *primary's* describe (or best effort)."""
        c = copy.deepcopy(c)
        c.update(kw)
        try:
            head = L.describe(*(c[a] for a in ("n", "K", "d", "scope", "kind", "mode")))
            c.update(head)
            return c, head
        except ValueError:
            m = {k: v for k, v in c.items() if k != "proof"}
            return c, m

    # positive controls
    for i in ("q08_2_4_lp_all", "s17_64_5_sdp_all", "s14_8_5_box_all", "s05_2_3_witness_all"):
        both("control_" + i, load(i), metas[i], expect="accept")

    # --- PSD: slightly negative pivot in one block (minimal integer perturbation)
    c = load("q11_43_3_sdp_all")
    blk_name = max(c["proof"]["dual"]["psd"], key=lambda k: len(c["proof"]["dual"]["psd"][k]))
    B = c["proof"]["dual"]["psd"][blk_name]
    m = len(B)
    # Schur complement of last diagonal entry w.r.t. leading block (exact)
    A = [[Fraction(v) for v in r] for r in B]
    for k in range(m - 1):
        p = A[k][k]
        if p == 0:
            continue
        for i in range(k + 1, m):
            f = A[i][k] / p
            for j in range(k + 1, m):
                A[i][j] -= f * A[k][j]
    schur = A[m - 1][m - 1]
    import math as _m
    need = B[m - 1][m - 1] - schur  # minimal admissible value for B[-1][-1]
    newv = _m.ceil(need) - 1 if need == int(need) else _m.floor(need)
    c2 = copy.deepcopy(c)
    c2["proof"]["dual"]["psd"][blk_name][m - 1][m - 1] = newv
    pos_ok = []
    try:
        L.fracfree(copy.deepcopy(c2["proof"]["dual"]["psd"][blk_name])); pos_ok.append("primary-psd-accept")
    except ValueError:
        pos_ok.append("primary-psd-reject")
    try:
        R.positive(c2["proof"]["dual"]["psd"][blk_name], m); pos_ok.append("indep-psd-accept")
    except ValueError:
        pos_ok.append("indep-psd-reject")
    results.append(("math", f"neg_pivot_isolated(block {blk_name}, diag {B[m-1][m-1]}->{newv}, schur={float(schur):.3g})", "reject", pos_ok[0], pos_ok[1], "", "OK" if all("reject" in x for x in pos_ok) else "UNEXPECTED", "", "", ""))
    both("neg_pivot_full_record", c2, metas["q11_43_3_sdp_all"])

    # --- PSD: asymmetric block
    c2 = copy.deepcopy(c)
    Bb = c2["proof"]["dual"]["psd"][blk_name]
    Bb[0][1] += 1
    both("asymmetric_block", c2, metas["q11_43_3_sdp_all"])
    # --- missing / extra block
    c2 = copy.deepcopy(c); del c2["proof"]["dual"]["psd"][blk_name]
    both("block_omitted", c2, metas["q11_43_3_sdp_all"])
    c2 = copy.deepcopy(c); c2["proof"]["dual"]["psd"]["99.0"] = [[1]]
    both("block_extra", c2, metas["q11_43_3_sdp_all"])
    # --- margin off by one
    c2 = copy.deepcopy(c); c2["proof"]["dual"]["margin"][0] += 1
    both("margin_plus_one", c2, metas["q11_43_3_sdp_all"])
    # --- sign flip on an inequality multiplier
    c2 = copy.deepcopy(c)
    hk = next(k for k, v in c2["proof"]["dual"]["linear"].items() if k.startswith("H") and v > 0)
    c2["proof"]["dual"]["linear"][hk] = -c2["proof"]["dual"]["linear"][hk]
    both("negative_shadow_multiplier", c2, metas["q11_43_3_sdp_all"])
    # --- unknown row label
    c2 = copy.deepcopy(c); c2["proof"]["dual"]["linear"]["Z9"] = 1
    both("unknown_row_label", c2, metas["q11_43_3_sdp_all"])

    # --- scope escalation: stabilizer SDP relabelled as general quantum
    c = load("s17_64_5_sdp_all")
    c2, m2 = remeta(c, scope="general_quantum", k="na")
    both("scope_stabilizer_to_general", c2, m2)
    # --- purity escalation: pure_stabilizer SDP relabelled as stabilizer/all
    c = load("p17_64_5_sdp_pure")
    c2, m2 = remeta(c, scope="stabilizer", mode="all")
    both("scope_pure_to_all", c2, m2)
    c = load("p06_2_3_sdp_pure")
    c2, m2 = remeta(c, scope="stabilizer", mode="all")
    both("p06_pure_to_all (true [[6,1,3]] exists!)", c2, m2)
    # --- impure-only exclusions promoted to all
    c = load("s17_8_6_impurity_impure")
    c2, m2 = remeta(c, mode="all")
    both("impure_to_all_impurity", c2, m2)
    c = load("s16_32_5_box_impure")
    c2, m2 = remeta(c, mode="all")
    both("impure_to_all_box16", c2, m2)
    # --- CSS exclusion promoted to stabilizer
    c = load("s14_8_5_css_css")
    c2, m2 = remeta(c, kind="sdp", mode="all")
    both("css_to_general_stabilizer", c2, m2)
    c2 = copy.deepcopy(c); c2["proof"] = c2["proof"][:-1]
    both("css_missing_rank", c2, metas["s14_8_5_css_css"])
    # --- LP K changed
    c = load("q14_11_5_lp_all")
    c2, m2 = remeta(c, K=10)
    both("lp_K_lowered", c2, m2)
    # --- point record claimed as LP exclusion
    c = load("q14_8_5_point_all")
    c2, m2 = remeta(c, kind="lp")
    both("point_as_exclusion", c2, m2)

    # --- witness tampering
    c = load("s11_2_5_witness_all")
    mt = metas["s11_2_5_witness_all"]
    rows = c["proof"]["rows"]
    n = c["n"]
    c2 = copy.deepcopy(c)
    r0 = rows[0]
    # flip one X bit to break commutation
    flip = "1" if r0[0] == "0" else "0"
    c2["proof"]["rows"][0] = flip + r0[1:]
    both("witness_noncommuting", c2, mt)
    c2 = copy.deepcopy(c); c2["proof"]["rows"][1] = rows[0]
    both("witness_rank_deficient", c2, mt)
    c2 = copy.deepcopy(c); c2["proof"]["minS"] += 1
    both("witness_wrong_minS", c2, mt)
    c2, m2 = remeta(c, d=6)
    both("witness_claims_higher_distance", c2, m2)
    c2, m2 = remeta(c, d=4)
    both("witness_claims_lower_distance", c2, m2)
    c2 = copy.deepcopy(c); c2["proof"]["rows"] = rows[:-1]
    both("witness_missing_generator", c2, mt)
    # witness with a different code of same parameters but wrong distance:
    w9 = load("s09_8_3_witness_all")
    c2, m2 = remeta(w9, d=4)
    both("witness_[[9,3,3]]_claimed_d4", c2, m2)

    # --- AME tampering
    c = load("q13_1_7_ame2_all")
    c2 = copy.deepcopy(c); c2["proof"]["minus"] = 0
    both("ame_wrong_sector", c2, metas["q13_1_7_ame2_all"])
    c2, m2 = remeta(c, n=6, d=4)
    both("ame_claim_AME(6,2)_which_exists", c2, m2)

    # --- box tampering
    c = load("s14_8_5_box_all")
    mt = metas["s14_8_5_box_all"]
    c2 = copy.deepcopy(c); c2["proof"]["candidates"] = c2["proof"]["candidates"][1:]; c2["proof"]["refutations"] = c2["proof"]["refutations"][1:]
    both("box_drop_candidate", c2, mt)
    c2 = copy.deepcopy(c)
    lim = next(k for k, v in c2["proof"]["limits"].items() if v > 0)
    c2["proof"]["limits"][lim] -= 1
    both("box_cap_lowered", c2, mt)
    c2 = copy.deepcopy(c); c2["proof"]["inverse"][0][0] += 1
    both("box_inverse_corrupt", c2, mt)
    c = load("s16_32_5_box_impure")
    mt = metas["s16_32_5_box_impure"]
    c2 = copy.deepcopy(c)
    kk = next(iter(c2["proof"]["refutations"][0]))
    c2["proof"]["refutations"][0][kk] += 1
    both("conditional_dual_corrupt", c2, mt)

    # --- split: drop/alter an F multiplier
    c = load("q14_296_3_split_all")
    mt = metas["q14_296_3_split_all"]
    c2 = copy.deepcopy(c)
    fk = next(k for k in c2["proof"]["dual"]["linear"] if k.startswith("F"))
    c2["proof"]["dual"]["linear"][fk] += 1
    both("split_F_multiplier_perturbed", c2, mt)
    c2 = copy.deepcopy(c); c2["proof"]["dual"]["linear"]["F1.1.1.0"] = 5
    both("split_odd_y_row_injected", c2, mt)
    c2 = copy.deepcopy(c); c2["proof"]["dual"]["linear"]["F1.0.0.3"] = 5
    both("split_undetected_row_injected", c2, mt)

    # --- type confusion via direct API (decode would reject; checks robustness)
    c = load("q08_2_4_lp_all")
    c2 = copy.deepcopy(c); c2["proof"]["dual"]["D0"] = "-8"
    both("api_string_multiplier", c2, metas["q08_2_4_lp_all"])
    c2 = copy.deepcopy(c); c2["proof"]["dual"]["D0"] = -8.0
    both("api_float_multiplier", c2, metas["q08_2_4_lp_all"], expect="reject")
    c2 = copy.deepcopy(c); c2["proof"]["below"] = [True] + c2["proof"]["below"][1:]
    both("api_bool_in_vector", c2, metas["q08_2_4_lp_all"], expect="reject")


def main():
    WORK.mkdir(parents=True, exist_ok=True)
    file_probes()
    math_probes()
    w = max(len(r[1]) for r in results)
    unexpected = 0
    for r in results:
        print(f"{r[0]:5} {r[1]:<{w}} expect={r[2]:<7} primary={r[3]:<14} indep={r[4]:<14} {r[5]} {r[6]}  {r[7]}")
        if r[6] != "OK":
            unexpected += 1
            print("        primary-out:", r[8], "| indep-out:", r[9])
    print(f"PROBES {len(results)} UNEXPECTED {unexpected}")
    for p in WORK.glob("probe_*"):
        for q in [p, *p.rglob("*")]:
            if q.is_dir() and not q.is_symlink():
                q.chmod(0o755)
        shutil.rmtree(p)


if __name__ == "__main__":
    main()
