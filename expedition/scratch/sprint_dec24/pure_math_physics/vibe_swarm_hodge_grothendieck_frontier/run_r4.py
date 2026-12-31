#!/usr/bin/env python3
"""run_r4.py — R4 certification runner for the hodge-grothendieck-frontier swarm
(Round 3 deliverable, @adversary-oracle).

Usage:
    run_r4.py --write [--jobs N]   run everything, write R4_RECEIPT.json and SHA256SUMS.txt
    run_r4.py --check [--jobs N]   run everything again and compare with those two files
    1 <= N <= 2 (parallel verification cap; default 2).

Runs verify_hg_frontier.py and mutate_hg_frontier.py across all three interpreter
modes (python3 -I -B, python3 -I -O -B, python3 -I -B -W error) requiring
byte-identical stdout per program, enforces the AST hygiene gate (zero bare
asserts, zero float/complex literals, zero true division, no banned names, import
allowlist), CLI usage-error tests, zero __pycache__/*.pyc, and the mutation
coverage cross-check (every verifier check has a mutant aimed at it). Writes /
verifies R4_RECEIPT.json and SHA256SUMS.txt over all final deliverables.

Zero floats, zero bare asserts, fail-closed. Exit codes: 0 PASS, 1 FAIL, 2 usage.
"""
import ast
import hashlib
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
VERIFY, MUTATE, SELF = "verify_hg_frontier.py", "mutate_hg_frontier.py", "run_r4.py"
MANUSCRIPT = "MANUSCRIPT_HG_FRONTIER.md"
SYNTHESIS = "HG_FRONTIER_SYNTHESIS.md"
AUDIT = "ADVERSARIAL_AUDIT.md"
B1 = "B1_CONGRUENCE_SHADOW.md"
V1MD = "VECTOR1_MOTIVES_POSITIVITY.md"
V2MD = "VECTOR2_ALBERT_CY3_CONES.md"
V3MD = "VECTOR3_HR2_TANNAKIAN_LAB.md"
RECEIPT, SUMS = "R4_RECEIPT.json", "SHA256SUMS.txt"
DELIVERABLES = (MANUSCRIPT, SYNTHESIS, AUDIT, B1, V1MD, V2MD, V3MD,
                VERIFY, MUTATE, SELF, RECEIPT)
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
IMPORTS = {"os", "sys", "re", "ast", "json", "hashlib", "random", "subprocess",
           "itertools", "fractions", "concurrent.futures", "math", "collections"}
MATH = {"gcd", "comb", "isqrt"}
BAD = ["assert x", "x = 1.5", "x = 2j", "x = a / b", "x /= 2", "x = float(1)",
       "x = complex(1)", "import socket", "import numpy", "from math import sqrt", "x = 1e3"]


def read(name):
    with open(os.path.join(HERE, name), "rb") as f:
        return f.read()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def lint(src, allow=()):
    """AST hygiene gate. Returns a list of (line, what) violations."""
    out = []
    for n in ast.walk(ast.parse(src)):
        at = getattr(n, "lineno", 0)
        if isinstance(n, ast.Assert):
            out.append((at, "assert statement"))
        elif isinstance(n, ast.Constant) and type(n.value).__name__ in ("float", "complex"):
            out.append((at, "inexact literal"))
        elif isinstance(n, ast.Div):
            out.append((at, "true division"))
        elif isinstance(n, ast.Name) and n.id in {"float", "complex", "eval", "__import__"} - set(allow):
            out.append((at, "name " + n.id))
        elif isinstance(n, ast.Name) and n.id == "exec" and "exec" not in allow:
            out.append((at, "name exec"))
        elif isinstance(n, ast.Import):
            out += [(at, "import " + a.name) for a in n.names if a.name not in IMPORTS]
        elif isinstance(n, ast.ImportFrom):
            if n.module not in IMPORTS:
                out.append((at, "import " + str(n.module)))
            elif n.module == "math":
                out += [(at, "math." + a.name) for a in n.names if a.name not in MATH]
    return out


def bytecode():
    bad = []
    for root, dirs, files in os.walk(HERE):
        if "__pycache__" in dirs:
            bad.append(os.path.relpath(os.path.join(root, "__pycache__"), HERE))
        for f in files:
            if f.endswith(".pyc"):
                bad.append(os.path.relpath(os.path.join(root, f), HERE))
    return bad


def gate():
    err = ["the gate accepts %r" % s for s in BAD if not lint(s)]
    for name in (VERIFY, MUTATE, SELF):
        allow = ("exec",) if name == MUTATE else ()
        err += ["%s:%s: %s" % (name, at, what) for at, what in lint(read(name).decode(), allow)]
    err += ["bytecode in " + b for b in bytecode()]
    for name in DELIVERABLES:
        if name == RECEIPT:
            continue
        if not os.path.isfile(os.path.join(HERE, name)):
            err.append("missing deliverable " + name)
    return err


def launch(mode, name, args, timeout=3600):
    return subprocess.run([sys.executable, *mode, os.path.join(HERE, name), *args],
                          capture_output=True, cwd=HERE, timeout=timeout)


def usage_errors(jobs):
    """Both programs must reject bad CLI with exit 2, usage on stderr, no stdout."""
    err, cases = [], []
    for name in (VERIFY, MUTATE):
        for args in (["--bogus"], ["--jobs"], ["--jobs", "x"], ["--jobs", "0"],
                     ["--jobs", "3"], ["extra"]):
            cases.append((name, args))
    for name, args in cases:
        p = launch(MODES[0], name, args, timeout=120)
        if p.returncode != 2 or p.stdout or not p.stderr or b"Traceback" in p.stderr:
            err.append("%s %r: exit %d stdout %dB stderr %dB" %
                       (name, args, p.returncode, len(p.stdout), len(p.stderr)))
    return err, len(cases)


def parse_checks(stdout):
    """Parse verifier stdout into [(group, label)]."""
    out = []
    for ln in stdout.decode().splitlines():
        if ln.startswith("ok   ") or ln.startswith("FAIL "):
            body = ln[5:] if ln.startswith("ok   ") else ln[5:]
            if ": " not in body:
                continue
            group, rest = body.split(": ", 1)
            label = rest.rsplit(" [", 1)[0]
            out.append((group, label))
    return out


def parse_aims(stdout):
    """Parse mutator stdout into [(group, want-prefix)] for killed mutants."""
    out = []
    for ln in stdout.decode().splitlines():
        if not ln.startswith("killed ["):
            continue
        rest = ln[len("killed ["):]
        _kind, rest2 = rest.split("] ", 1)
        group, wantnote = rest2.split(": ", 1)
        want = wantnote.rsplit(" (", 1)[0]
        out.append((group, want))
    return out


def run_all(jobs):
    err = gate()
    if err:
        return err, None
    err, usages = usage_errors(jobs)
    runs, last = [], {}
    for mode in MODES:
        for name in (VERIFY, MUTATE):
            p = launch(mode, name, ["--jobs", str(jobs)])
            lines = p.stdout.decode().splitlines()
            last[name] = p.stdout
            runs.append({"mode": " ".join(mode), "program": name, "exit": p.returncode,
                         "stdout_sha256": digest(p.stdout),
                         "summary": lines[-1] if lines else ""})
            if p.returncode or p.stderr:
                err.append("%s %s: exit %d %s" % (name, " ".join(mode), p.returncode,
                                                  p.stderr.decode()[-300:]))
    for name in (VERIFY, MUTATE):
        if len({r["stdout_sha256"] for r in runs if r["program"] == name}) != 1:
            err.append(name + ": output depends on the mode")
    err += ["bytecode in " + b for b in bytecode()]
    checks = parse_checks(last[VERIFY])
    aims = parse_aims(last[MUTATE])
    err += ["no mutant for %s: %s" % (g, c) for g, c in checks
            if not any(g == h and c.startswith(w) for h, w in aims)]
    totals = ["%d checks" % len(checks), "%d mutants" % len(aims)]
    audit_text = read(AUDIT).decode()
    for t in totals:
        if t not in audit_text:
            err.append("%s: does not state '%s'" % (AUDIT, t))
    receipt = {"status": "PASS" if not err else "FAIL", "checks": len(checks),
               "mutants": len(aims), "usage_tests": usages, "runs": runs,
               "sources": {n: digest(read(n)) for n in
                           (MANUSCRIPT, SYNTHESIS, AUDIT, B1, V1MD, V2MD, V3MD,
                            VERIFY, MUTATE, SELF)}}
    return err, (json.dumps(receipt, indent=1, sort_keys=True) + "\n").encode()


def sums():
    names = sorted(DELIVERABLES)
    return "".join("%s  %s\n" % (digest(read(n)), n) for n in names).encode()


def main():
    argv, jobs = sys.argv[1:], 2
    if not argv or argv[0] not in ("--write", "--check") or not (
            len(argv) == 1 or len(argv) == 3 and argv[1] == "--jobs" and argv[2] in ("1", "2")):
        sys.stderr.write("usage: run_r4.py --write|--check [--jobs 1..2]\n")
        return 2
    if len(argv) == 3:
        jobs = int(argv[2])
    err, receipt = run_all(jobs)
    if not err and argv[0] == "--write":
        for name, data in ((RECEIPT, receipt), (SUMS, None)):
            with open(os.path.join(HERE, name), "wb") as f:
                f.write(sums() if data is None else data)
    elif not err:
        if not os.path.exists(os.path.join(HERE, RECEIPT)) or read(RECEIPT) != receipt:
            err.append("the receipt differs")
        elif not os.path.exists(os.path.join(HERE, SUMS)) or read(SUMS) != sums():
            err.append("the checksums differ")
    for e in err:
        print("FAIL:", e)
    if err:
        return 1
    r = json.loads(receipt)
    print("R4 PASS: %d checks, %d mutants killed, %d modes, %d usage tests"
          % (r["checks"], r["mutants"], len(MODES), r["usage_tests"]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
