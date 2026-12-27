#!/usr/bin/env python3
"""Adversarial mutation suite and interpreter-mode parity check for StructCert-Q.

Every case runs under production verification and again without hashing.
For the digest-only swap, retain the self-digest check in the second run.
EXEC_ERROR never counts as a rejection.
"""
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import audit_cases
import check_struct_certificate as chk  # noqa: E402

SV, MB, VC, BF = ("seismic_survival", "seismic_modal_blindness",
                  "vertical_collapse_bracket", "bridge_flutter")
BIND, MATH, SCHEMA = "BINDING_MISMATCH", "MATH_REJECT", "SCHEMA_REJECT"


def dump(c):
    return json.dumps(c, sort_keys=True, separators=(",", ":"))


def rehash(c):
    c["statement_sha256"] = hashlib.sha256(dump(c["statement"]).encode()).hexdigest()


def put(*path_value):
    """Edit function: assign a value at a path."""
    *path, value = path_value

    def edit(c):
        for k in path[:-1]:
            c = c[k]
        c[path[-1]] = value
    return edit


def many(*edits):
    def edit(c):
        for e in edits:
            e(c)
    return edit


def scale_matrix(q, *path):
    def edit(c):
        for k in path:
            c = c[k]
        for r in c:
            r[:] = [str(F(x) * q) for x in r]
    return edit


def shrink_picard(c):
    row = c["witness"]["nonlinear"]["steps"][20]
    for i in range(4):
        mid = (row[2 * i] + row[2 * i + 1]) // 2
        row[2 * i] = (row[2 * i] + mid) // 2
        row[2 * i + 1] = (row[2 * i + 1] + mid) // 2


def flip_witness(c):
    row = c["witness"]["nonlinear"]["steps"][-1]
    row[12], row[13] = -row[13], -row[12]


def truncate(n, *path):
    def edit(c):
        for k in path:
            c = c[k]
        del c[-n:]
    return edit


def off_diagonal(c):
    P = c["witness"]["P"]
    P[0][1] = P[1][0] = str(-F(P[0][1]) * 3)


def drop_cell(c):
    del c["witness"]["cover_bare"][3]


def raise_ceiling(key, cover, new):
    def edit(c):
        s = c["statement"]
        s[key] = new
        s["gain_over_safe"] = str(F(s["U_safe_tmd"]) / F(s["U_safe_bare"]) - 1)
        s["gain_over_flutter"] = str(F(s["U_safe_tmd"]) / F(s["U_flutter_bare"]) - 1)
        c["witness"][cover][-1]["U_hi"] = new
    return edit


def zero_width_row(c):
    row = c["witness"]["safe"]["fall"]["steps"][-1]
    row[8] = row[9] = row[8] // 2


S, W = "statement", "witness"
P_ = "params"
# (label, certificate, edit, recompute statement hash?, shipped status, audit status)
STRUCTURAL = [
    ("weakened P-Delta: gravity 9.81 to 8", MB, put(S, P_, "g", "8"), 1, BIND, MATH),
    ("weakened P-Delta: doubled storey height", MB, put(S, P_, "story_height", "7"), 1, BIND, MATH),
    ("softening coefficient halved", MB, put(S, P_, "alpha", "1075/2"), 1, BIND, MATH),
    ("understated ground pulse", MB, put(S, "pulse", 0, "amp", "1"), 1, BIND, MATH),
    ("inflated collapse drift limit", MB, put(S, "drift_collapse", "1/5"), 1, BIND, MATH),
    ("understated linear peak bound", MB, put(S, "linear_drift_bound", "9/100"), 1, BIND, MATH),
    ("forged Picard box", MB, shrink_picard, 0, MATH, MATH),
    ("flipped collapse witness", MB, flip_witness, 0, MATH, MATH),
    ("collapse tube truncated before collapse", MB, truncate(6, W, "nonlinear", "steps"), 0, MATH, MATH),
    ("linear tube truncated inside the pulse", MB, truncate(230, W, "linear_first_order", "tube", "steps"), 0, MATH, MATH),
    ("forged linear tail matrix", MB, scale_matrix(F(1, 50), W, "linear_tangent_pdelta", "P_tail"), 0, MATH, MATH),
    ("time step doubled", MB, put(W, "nonlinear", "h", "1/25"), 0, MATH, MATH),
    ("overstated admissible ground acceleration", SV, put(S, "a_bar", "9/10"), 1, BIND, MATH),
    ("ground acceleration bound edited, hash kept", SV, put(S, "a_bar", "9/10"), 0, BIND, MATH),
    ("certified drift tightened without proof", SV, put(S, "drift_cert", "1/25"), 1, BIND, MATH),
    ("superstructure damping range widened", SV, put(S, P_, "cs", ["1/10", "7/5"]), 1, BIND, MATH),
    ("collapse drift past zero capacity", SV, put(S, "drift_collapse", "1/5"), 1, BIND, MATH),
    ("Lyapunov matrix sign flip off diagonal", SV, off_diagonal, 0, MATH, MATH),
    ("Lyapunov matrix rescaled", SV, scale_matrix(F(1, 2), W, "P"), 0, MATH, MATH),
    ("Lyapunov matrix zeroed", SV, scale_matrix(F(0), W, "P"), 0, MATH, MATH),
    ("Lyapunov matrix asymmetric", SV, put(W, "P", 0, 1, "0"), 0, MATH, MATH),
    ("timing tolerance widened to toppling value", VC, many(put(S, "safe", "tau", "99/500"),
        put(W, "safe", "held", "h", "99/4000")), 1, BIND, MATH),
    ("eccentricity tolerance widened to toppling value", VC, put(S, "safe", "ecc", "31/100"), 1, BIND, MATH),
    ("safe tilt threshold tightened", VC, put(S, "theta_safe", "9/100"), 1, BIND, MATH),
    ("toppling point moved inside the safe box", VC, put(S, "unsafe", "tau", "17/100"), 1, BIND, MATH),
    ("fall tube stops before impact", VC, truncate(10, W, "safe", "fall", "steps"), 0, MATH, MATH),
    ("safe final tilt halved", VC, zero_width_row, 0, MATH, MATH),
    ("roof clearance understated", VC, put(S, "roof_clearance", "2"), 1, BIND, MATH),
    ("overstated bare flutter-free speed", BF, raise_ceiling("U_safe_bare", "cover_bare", "79/2"), 1, BIND, MATH),
    ("overstated damped flutter-free speed", BF, raise_ceiling("U_safe_tmd", "cover_tmd", "52"), 1, BIND, MATH),
    ("damper removed", BF, put(S, "tmd", "mu", "1/1000000"), 1, BIND, MATH),
    ("gain percentage inflated", BF, put(S, "gain_over_safe", "1/2"), 1, BIND, MATH),
    ("understated flutter speed", BF, many(put(S, "U_flutter_bare", "77/2"),
        put(S, "gain_over_flutter", "18/77")), 1, BIND, MATH),
    ("wind-speed cell removed", BF, drop_cell, 0, MATH, MATH),
    ("instability form negated", BF, scale_matrix(F(-1), W, "chetaev", "S"), 0, MATH, MATH),
    ("escape start moved to equilibrium", BF, put(W, "chetaev", "x0", ["0"] * 4), 0, MATH, MATH),
    ("decay rate overstated", BF, put(S, "decay_rate", "1/50"), 1, BIND, MATH),
    ("boolean injected as integer", MB, put(W, "nonlinear", "steps", 0, 0, True), 0, SCHEMA, SCHEMA),
    ("unknown key added", SV, put(W, "note", "trusted"), 0, SCHEMA, SCHEMA),
    ("non-reduced rational", SV, put(S, "a_bar", "14/20"), 1, BIND, SCHEMA),
    ("zero denominator", SV, put(W, "tau", "1/0"), 0, SCHEMA, SCHEMA),
]


def textual(certs):
    sv = certs[SV]
    sha = json.loads(sv)["statement_sha256"]
    other = json.loads(certs[BF])["statement_sha256"]
    dup = sv.replace('"schema":', '"schema":"structcert-q/1","schema":', 1)
    tau = '"tau":"%s"' % json.loads(sv)["witness"]["tau"]
    return [
        ("swapped statement_sha256", SV, sv.replace(sha, other), BIND, BIND),
        ("certificate for another benchmark", SV, certs[MB], BIND, BIND),
        ("duplicate key", SV, dup, SCHEMA, SCHEMA),
        ("float injected", SV, sv.replace(tau, '"tau":0.46'), SCHEMA, SCHEMA),
        ("NaN token", SV, sv.replace(tau, '"tau":NaN'), SCHEMA, SCHEMA),
        ("Infinity token", SV, sv.replace(tau, '"tau":Infinity'), SCHEMA, SCHEMA),
        ("truncated file", SV, sv[:-20], SCHEMA, SCHEMA),
        ("deeply nested JSON", SV, "[" * 200000, SCHEMA, SCHEMA),
        ("oversized integer literal", SV, sv.replace(tau, '"tau":' + "9" * 6000), SCHEMA, SCHEMA),
    ]


def judge(case):
    text, name, digest_only = case
    a = chk.verify_text(text, name)
    b = chk.verify_text(text, name, pinned=False, check_hash=digest_only)
    return a, b


def main():
    path = os.path.join(HERE, "check_struct_certificate.py")
    modes = [["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]]
    procs = [subprocess.Popen([sys.executable] + m + [path, "--all", "--json"],
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE) for m in modes]
    certs = {}
    for n in (SV, MB, VC, BF):
        with open(os.path.join(HERE, "certificates", n + ".json")) as fh:
            certs[n] = fh.read()
    cases = []
    for label, name, edit, again, want, want_math in STRUCTURAL:
        c = json.loads(certs[name])
        edit(c)
        if again:
            rehash(c)
        text = dump(c)
        if text == certs[name].strip():
            raise ValueError("mutation is a no-op: " + label)
        cases.append((label, name, text, want, want_math))
    for row in textual(certs):
        if row[2] == certs[row[1]]:
            raise ValueError("mutation is a no-op: " + row[0])
        cases.append(row)
    extra = list(audit_cases.cases(certs))
    cases.extend(extra)
    if len({(name, body) for _, name, body, _, _ in cases}) != len(cases):
        raise ValueError("duplicate mutation")
    print("additional mutations: %d  arithmetic controls: %d" % (len(extra), audit_cases.primitives(chk)))
    killed = false_accepts = crashes = 0
    with ProcessPoolExecutor(max_workers=3) as pool:
        judged = list(pool.map(judge, [(c[2], c[1], c[0] == "swapped statement_sha256") for c in cases]))
    for (label, name, text, want, want_math), (a, b) in zip(cases, judged):
        got = (a["status"], b["status"])
        good = got == (want, want_math)
        killed += good
        false_accepts += "ACCEPT" in got
        crashes += "EXEC_ERROR" in got
        print("%-4s %-50s %-17s %-16s %s" % ("ok" if good else "FAIL", label, got[0], got[1], b["reason"]))
    # end to end: a tampered file through the command line must exit 1
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, "bad.json")
        with open(f, "w") as fh:
            fh.write(cases[0][2])
        cmd = [sys.executable, "-I", "-B", path, "--json"]
        cli = subprocess.run(cmd + [f], capture_output=True)
        os.mkdir(os.path.join(d, "other"))
        valid = os.path.join(d, "other", "bad.json")
        with open(valid, "w") as fh:
            fh.write(certs[SV])
        mixed = subprocess.run(cmd + [f, valid], capture_output=True)
        result = json.loads(mixed.stdout)
        cli_ok = (not cli.stderr and not mixed.stderr and cli.returncode == mixed.returncode == 1
                  and result["total"] == 2 and result["accepted"] == 1
                  and result["verdict"] == "REJECT"
                  and json.loads(cli.stdout)["verdict"] == "REJECT")
    outs = [p.communicate() + (p.returncode,) for p in procs]
    same = all(o[0] == outs[0][0] and o[1] == b"" and o[2] == 0 for o in outs)
    summary = json.loads(outs[0][0])
    print("valid certificates accepted: %d/%d" % (summary["accepted"], summary["total"]))
    print("mutations killed: %d/%d  false accepts: %d  crashes: %d" % (killed, len(cases), false_accepts, crashes))
    print("single and mixed basename CLI rejection: %s" % cli_ok)
    print("three-mode byte parity: %s  sha256 %s" % (same, hashlib.sha256(outs[0][0]).hexdigest()))
    ok = (same and killed == len(cases) and not false_accepts and not crashes
          and summary["verdict"] == "ACCEPT" and cli_ok
          and summary["accepted"] == summary["total"] == 4
          and set(summary["results"]) == set(certs)
          and all(r["status"] == "ACCEPT" for r in summary["results"].values()))
    print("RESULT: " + ("PASS" if ok else "FAIL"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
