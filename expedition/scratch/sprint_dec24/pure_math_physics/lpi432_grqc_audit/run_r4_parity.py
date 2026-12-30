#!/usr/bin/env python3
"""R4 parity harness (clean-room).

Runs verify_glennie_j3o.py AND mutate_glennie_j3o.py under three interpreter modes
(-I -B, -I -O -B, -I -B -W error), all six jobs concurrently, and requires for each script:
exit 0 in every mode, empty stderr, byte-identical stdout across modes, identical JSON report
across modes (verifier), 100% mutation kill rate with 0 survivors / 0 invalid mutants.
Also scans every audit-authored .py file for bare `assert` statements (tokenize-based).

Usage: python3 -I -B run_r4_parity.py [--json OUT.json] [--mut-jobs N]
"""
import hashlib
import io
import json
import os
import subprocess
import sys
import tokenize
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
V = os.path.join(HERE, "verify_glennie_j3o.py")
M = os.path.join(HERE, "mutate_glennie_j3o.py")
MODES = [["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]]
AUTHORED_DIRS = ["", "scripts", "agent_scripts"]


def sha(b):
    return hashlib.sha256(b).hexdigest()


def bare_asserts(path):
    with open(path, encoding="utf-8") as fh:
        src = fh.read()
    toks = tokenize.generate_tokens(io.StringIO(src).readline)
    return [t.start[0] for t in toks if t.type == tokenize.NAME and t.string == "assert"]


def run_verify(k):
    flags = MODES[k]
    jpath = os.path.join(HERE, "glennie_report_mode%d.json" % k)
    p = subprocess.run([sys.executable] + flags + [V, "--json", jpath], capture_output=True, timeout=1800)
    with open(jpath, "rb") as fh:
        jb = fh.read()
    out = p.stdout.decode()
    return {"flags": " ".join(flags), "exit": p.returncode, "stdout_sha256": sha(p.stdout),
            "json_sha256": sha(jb), "stderr": p.stderr.decode()[-500:],
            "n_PASS_lines": sum(1 for ln in out.splitlines() if ln.startswith("PASS")),
            "n_FAIL_lines": sum(1 for ln in out.splitlines() if ln.startswith("FAIL")),
            "summary": [ln for ln in out.splitlines() if ln.startswith("SUMMARY")]}


def run_mutate(k, jobs):
    flags = MODES[k]
    jpath = os.path.join(HERE, "mutation_report_mode%d.json" % k)
    p = subprocess.run([sys.executable] + flags + [M, "--jobs", str(jobs), "--json", jpath],
                       capture_output=True, timeout=3600)
    with open(jpath, encoding="utf-8") as fh:
        rep = json.load(fh)
    muts = rep["mutants"]
    return {"flags": " ".join(flags), "exit": p.returncode, "stdout_sha256": sha(p.stdout),
            "stderr": p.stderr.decode()[-500:],
            "n_mutants": rep["n_mutants"], "n_valid": rep["n_valid"], "n_killed": rep["n_killed"],
            "kill_rate": rep["kill_rate"],
            "n_survivors": sum(1 for r in muts if r["valid"] and not r["killed"]),
            "n_invalid": sum(1 for r in muts if not r["valid"]),
            "n_killed_by_check_fail": sum(1 for r in muts if r.get("how") == "check_fail"),
            "n_killed_by_exception_exit": sum(1 for r in muts if r.get("how") == "crash"),
            "n_killed_by_timeout": sum(1 for r in muts if r.get("how") == "timeout"),
            "baseline_exit": rep["baseline_exit"], "static_hygiene_issues": rep["static_hygiene_issues"],
            "mutant_outcomes_sha256": sha(json.dumps([(r["mutant"], r["killed"], r.get("how"))
                                                      for r in muts]).encode()),
            "PASS": rep["PASS"]}


def main(argv):
    out_json = argv[argv.index("--json") + 1] if "--json" in argv else None
    mjobs = int(argv[argv.index("--mut-jobs") + 1]) if "--mut-jobs" in argv else 4
    with ThreadPoolExecutor(max_workers=6) as ex:
        fv = [ex.submit(run_verify, k) for k in range(3)]
        fm = [ex.submit(run_mutate, k, mjobs) for k in range(3)]
        vr = [f.result() for f in fv]
        mr = [f.result() for f in fm]
    authored = []
    for d in AUTHORED_DIRS:
        dd = os.path.join(HERE, d)
        for fn in sorted(os.listdir(dd)):
            if fn.endswith(".py"):
                authored.append(os.path.join(d, fn) if d else fn)
    asserts = {f: bare_asserts(os.path.join(HERE, f)) for f in authored}
    v_ok = (all(r["exit"] == 0 and not r["stderr"] for r in vr)
            and len({r["stdout_sha256"] for r in vr}) == 1 and len({r["json_sha256"] for r in vr}) == 1)
    m_ok = (all(r["exit"] == 0 and not r["stderr"] and r["PASS"] and r["n_survivors"] == 0
                and r["n_invalid"] == 0 and r["n_killed"] == r["n_mutants"] for r in mr)
            and len({r["stdout_sha256"] for r in mr}) == 1)
    a_ok = all(not v for v in asserts.values())
    rep = {"python": sys.version.split()[0],
           "env": {"CUDA_VISIBLE_DEVICES": os.environ.get("CUDA_VISIBLE_DEVICES"),
                   "PYTHONDONTWRITEBYTECODE": os.environ.get("PYTHONDONTWRITEBYTECODE")},
           "verifier_sha256": sha(open(V, "rb").read()), "mutator_sha256": sha(open(M, "rb").read()),
           "verify_runs": vr, "verify_parity_pass": v_ok,
           "mutation_runs": mr, "mutation_parity_pass": m_ok,
           "note_mutant_subprocess_flags": "each mutant verifier child is always run with -I -B; the outer "
                                           "mode applies to the mutation harness process itself",
           "authored_py_files": authored, "bare_assert_lines": asserts, "zero_bare_asserts": a_ok,
           "R4_PASS": v_ok and m_ok and a_ok}
    print(json.dumps(rep, indent=1))
    if out_json:
        with open(out_json, "w", encoding="utf-8") as fh:
            json.dump(rep, fh, indent=1)
    return 0 if rep["R4_PASS"] else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
