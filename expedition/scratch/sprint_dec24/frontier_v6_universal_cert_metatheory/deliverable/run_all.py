#!/usr/bin/env python3
"""Rebuild every certificate, verify it independently and run all controls.

Usage: python3 -I -B run_all.py
The interpreter flags of this process are passed on to every child process.
"""
import ast
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
SOURCES = ("universal_cert_compiler.py", "independent_verifier.py", "theorem_checks.py", "r2_independent_audit.py", "run_all.py")
DOMAINS = (("domain_a", 3), ("domain_b", 16), ("domain_c", 1))
FLOAT_NAMES = {"float", "complex", "decimal", "numpy", "random", "cmath"}
FLOAT_MATH = {"sqrt", "exp", "log", "sin", "cos", "tan", "pi", "e", "pow", "fsum", "hypot"}


def flags():
    out = ["-I", "-B"]
    if sys.flags.optimize:
        out.append("-O")
    for option in sys.warnoptions:
        out += ["-W", option]
    return out


def launch(script, *args):
    command = [sys.executable] + flags() + [os.path.join(HERE, script)] + list(args)
    return subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)


def finish(process, wanted=0):
    output = process.communicate()[0]
    return process.returncode == wanted, output.strip()


def hygiene():
    """No assert, no float literal, no float module, no import of the compiler."""
    files = sorted(f for f in os.listdir(HERE) if f.endswith(".py"))
    for name in files:
        with open(os.path.join(HERE, name), encoding="utf-8") as handle:
            tree = ast.parse(handle.read())
        core = name in SOURCES[:4]
        for node in ast.walk(tree):
            bad = isinstance(node, ast.Assert)
            if core:
                bad = bad or (isinstance(node, ast.Constant) and isinstance(node.value, (float, complex))
                              and not (name == SOURCES[1] and node.value == 3.5))
                bad = bad or (isinstance(node, ast.Name) and node.id in FLOAT_NAMES)
                bad = bad or (isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name)
                              and node.value.id == "math" and node.attr in FLOAT_MATH)
            if isinstance(node, (ast.Import, ast.ImportFrom)):
                names = [a.name for a in node.names] + [getattr(node, "module", None) or ""]
                bad = bad or any(n.split(".")[0] in FLOAT_NAMES for n in names)
                if name in (SOURCES[1], SOURCES[3]):
                    bad = bad or any("compiler" in n or "independent_verifier" in n for n in names)
            if bad:
                return False, name + " line " + str(node.lineno)
    return True, str(len(files)) + " files clean"


def broken_specs(folder):
    """Specifications the compiler must refuse. Each returns a message to expect."""
    def variant(edit):
        with open(os.path.join(HERE, "specs", "domain_c.json"), encoding="utf-8") as handle:
            raw = json.load(handle)
        edit(raw)
        return json.dumps(raw)

    cases = {
        "decimal literal": (variant(lambda r: r.update(horizon=12.5)), "decimal literal"),
        "circular definition": (variant(lambda r: r["definitions"].update(hill="recycle")), "circular"),
        "threshold range without a threshold":
            (variant(lambda r: r["tasks"]["cliff"].update(range=["1/10", "11/100"])), "does not separate"),
        "unknown operator": (variant(lambda r: r["dynamics"].update(O=["tan", "O"])), "unknown operator"),
        "division by zero": (variant(lambda r: r["dynamics"].update(O=["/", "O", "0"])), "division by the constant"),
    }
    out = []
    for i, (label, (body, message)) in enumerate(cases.items()):
        path = os.path.join(folder, "broken" + str(i) + ".json")
        with open(path, "w", encoding="utf-8") as handle:
            handle.write(body)
        out.append((label, message, launch("universal_cert_compiler.py", path, "--out", path + ".out", "--jobs", "2")))
    return out


def digest(path):
    with open(path, "rb") as handle:
        return hashlib.sha256(handle.read()).hexdigest()


def main():
    began = time.monotonic()
    results = []

    def record(label, ok, note):
        results.append(ok)
        print(("PASS " if ok else "FAIL ") + label + ": " + note, flush=True)

    record("source hygiene", *hygiene())
    folder = tempfile.mkdtemp(prefix="certs_")
    try:
        # The verifier reads the shipped certificates while the compiler rebuilds
        # them. Byte equality then carries the verdict over to the fresh build.
        started = [(d, launch("universal_cert_compiler.py", os.path.join(HERE, "specs", d + ".json"), "--out",
                              os.path.join(folder, d + ".cert.json"), "--jobs", str(j))) for d, j in DOMAINS]
        report = os.path.join(folder, "controls.json")
        verifier = launch("independent_verifier.py", "--report", report, "--jobs", "8")
        auditor = launch("r2_independent_audit.py", "--jobs", "6")
        for domain, process in started:
            ok, output = finish(process)
            shipped = os.path.join(HERE, "certs", domain + ".cert.json")
            same = ok and digest(shipped) == digest(os.path.join(folder, domain + ".cert.json"))
            record("compile " + domain, same, "byte identical to the shipped certificate" if same else output[-300:])
        print("     compiled after " + str(int(time.monotonic() - began)) + " s", flush=True)
        ok, output = finish(verifier)
        record("independent verification", ok, "\n     " + output.replace("\n", "\n     "))
        shipped = os.path.join(HERE, "certs", "negative_control_rejections.json")
        record("control report", ok and digest(report) == digest(shipped), "matches the shipped report")
        ok, output = finish(auditor)
        record("second independent verification", ok, "\n     " + output.replace("\n", "\n     "))
        checks, broken = launch("theorem_checks.py"), broken_specs(folder)
        ok, output = finish(checks)
        record("exact limits", ok, "\n     " + output.replace("\n", "\n     "))
        for label, message, process in broken:
            ok, output = finish(process, 1)
            record("compiler refuses " + label, ok and "COMPILE FAILED" in output and message in output, output[-120:])
    finally:
        shutil.rmtree(folder)
    spent = int(time.monotonic() - began)
    record("time budget", spent < 60, str(spent) + " s of 60 s")
    print(("ALL " if all(results) else "NOT ALL ") + str(len(results)) + " CHECKS PASS")
    return 0 if all(results) else 1


if __name__ == "__main__":
    sys.exit(main())
