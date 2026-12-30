#!/usr/bin/env python3
"""3x R4 parity for the blinded audit scripts, plus AST hygiene of all of them.

For each script: 3 repetitions x 3 modes (-I -B | -I -O -B | -I -B -W error).
Require exit 0, empty stderr, identical stdout bytes across all 9 runs.
Writes ../audit_out/R4_own.json.  Sequential (one worker process at a time).
"""
import ast
import hashlib
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(HERE), "audit_out", "R4_own.json")
SCRIPTS = ["hr3519_audit.py", "hr3519_brute.py", "hr3519_probes.py", "run_r4_own.py"]
RUN = ["hr3519_audit.py", "hr3519_brute.py", "hr3519_probes.py"]
MODES = (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"])


def hygiene(path):
    with open(path, encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    bad = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            bad.append("assert@%d" % node.lineno)
        elif isinstance(node, ast.Div):
            bad.append("truediv")
        elif isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            bad.append("floatlit@%d" % node.lineno)
        elif isinstance(node, ast.Name) and node.id in ("fl" + "oat", "com" + "plex"):
            bad.append("floatname@%d" % node.lineno)
    return bad


def main():
    report = {"hygiene": {}, "parity": {}}
    ok = True
    for s in SCRIPTS:
        bad = hygiene(os.path.join(HERE, s))
        report["hygiene"][s] = bad
        print("hygiene %-18s %s" % (s, "clean" if not bad else bad))
        ok = ok and not bad
    env = dict(os.environ, CUDA_VISIBLE_DEVICES="")
    for s in RUN:
        digests = []
        runs = []
        for rep in (1, 2, 3):
            for flags in MODES:
                p = subprocess.run([sys.executable] + flags + [os.path.join(HERE, s)],
                                   cwd=HERE, capture_output=True, env=env, timeout=7200)
                d = hashlib.sha256(p.stdout).hexdigest()
                digests.append(d)
                runs.append({"rep": rep, "flags": flags, "exit": p.returncode,
                             "stderr_bytes": len(p.stderr), "stdout_sha256": d})
                good = p.returncode == 0 and not p.stderr
                ok = ok and good
                print("%-18s rep=%d %-22s exit=%d stderr=%d sha=%s" %
                      (s, rep, " ".join(flags), p.returncode, len(p.stderr), d[:16]))
                sys.stdout.flush()
        same = len(set(digests)) == 1
        ok = ok and same
        report["parity"][s] = {"identical_stdout": same, "runs": runs}
        print("%-18s 9/9 identical stdout: %s" % (s, same))
    report["all_ok"] = ok
    with open(OUT, "w", encoding="utf-8") as f:
        f.write(json.dumps(report, indent=1, sort_keys=True) + "\n")
    print("R4_OWN:", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
