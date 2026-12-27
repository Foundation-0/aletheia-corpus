#!/usr/bin/env python3
"""Release check: source hygiene, three-mode parity of every script, SHA256SUMS."""
import ast
import hashlib
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
MODES = (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"])
SCRIPTS = ("aero_engine.py", "verify_aero_certs.py", "mutation_tests.py", "run_all.py")
CERTS = ("cert1_static_blindness", "cert2_survival_cliff", "cert3_escape_envelope", "cert4_obstruction")
BANNED_MODULES = {"math", "cmath", "numpy", "decimal", "random", "statistics", "time"}
VERIFIER_IMPORTS = {"hashlib", "json", "os", "re", "sys", "fractions", "itertools"}
CONTENT = sorted([*SCRIPTS, "FINDINGS.md", "README.md", *("certs/" + c + ".json" for c in CERTS)])


def read(path):
    with open(os.path.join(HERE, path), "rb") as fh:
        return fh.read()


def hygiene(name):
    bad = []
    for n in ast.walk(ast.parse(read(name))):
        line = getattr(n, "lineno", 0)
        if isinstance(n, ast.Assert):
            bad.append((line, "assert"))
        if isinstance(n, ast.Constant) and type(n.value).__name__ in ("float", "complex"):
            bad.append((line, "inexact literal"))
        symbol = getattr(n, "id", None) or getattr(n, "attr", None)
        if symbol in ("float", "complex", "round", "__import__"):
            bad.append((line, symbol))
        if isinstance(n, (ast.Import, ast.ImportFrom)):
            mods = [a.name for a in n.names] if isinstance(n, ast.Import) else [n.module or ""]
            if any(m.split(".")[0] in BANNED_MODULES for m in mods):
                bad.append((line, "import"))
            if name == "verify_aero_certs.py" and (set(mods) - VERIFIER_IMPORTS or getattr(n, "level", 0)):
                bad.append((line, "verifier dependency"))
        if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Div) and all(
                isinstance(s, ast.Constant) for s in (n.left, n.right)):
            bad.append((line, "integer true division"))
    return bad


def launch(args):
    mode, script, extra = args
    r = subprocess.run([sys.executable] + mode + [os.path.join(HERE, script)] + extra,
                       capture_output=True, text=True, check=False)
    return r.returncode, r.stdout, r.stderr


def parity(script, extra=()):
    with ThreadPoolExecutor(3) as ex:
        rs = list(ex.map(launch, [(m, script, list(extra)) for m in MODES]))
    ok = all(r[0] == 0 and r[2] == "" for r in rs) and len({r[1] for r in rs}) == 1
    print("parity", script, " ".join(extra), "ok" if ok else "FAILED")
    if not ok:
        for r in rs:
            print(r[0], r[1][-600:], r[2][-600:])
    return ok, rs[0][1]


def rebuild():
    """Regenerate the certificates in all three modes and compare bytes with the shipped ones."""
    with tempfile.TemporaryDirectory() as tmp:
        dirs = [os.path.join(tmp, str(i)) for i in range(3)]
        with ThreadPoolExecutor(3) as ex:
            rs = list(ex.map(launch, [(m, "aero_engine.py", ["--out", d]) for m, d in zip(MODES, dirs)]))
        ok = all(r[0] == 0 and r[2] == "" for r in rs) and len({r[1] for r in rs}) == 1
        if not ok:
            for code, _, err in rs:
                print("engine exit", code, err[-600:])
        for d in dirs:
            if not os.path.isdir(d) or sorted(os.listdir(d)) != sorted(c + ".json" for c in CERTS):
                ok = False
                continue
            for c in CERTS:
                path = os.path.join(d, c + ".json")
                if not os.path.exists(path):
                    ok = False
                    continue
                with open(path, "rb") as fh:
                    ok = ok and fh.read() == read("certs/" + c + ".json")
    print("rebuild aero_engine.py 3 modes, byte-identical certificates", "ok" if ok else "FAILED")
    return ok


def snapshot():
    expected = set(CONTENT) | {"certs"}
    found = {os.path.relpath(os.path.join(root, item), HERE)
             for root, dirs, files in os.walk(HERE) for item in dirs + files}
    extra = found - expected - {"SHA256SUMS"}
    if expected - found or extra or any(os.path.islink(os.path.join(HERE, f)) for f in found):
        raise ValueError("check inventory, links and bytecode: " + str(sorted((expected - found) | extra)))
    for doc in ("README.md", "FINDINGS.md"):
        data = read(doc).decode("utf-8")
        if not data.strip() or re.search(r"\u2014|/home/|Track S|EXP-|SOP-|CS-|LPI-|AUDIT-|R4|Strike|Round|Wave", data):
            raise ValueError("prose hygiene " + doc)
        if doc == "FINDINGS.md" and len(data.splitlines()) > 35:
            raise ValueError("findings length")
    return "".join(hashlib.sha256(read(n)).hexdigest() + "  " + n + "\n" for n in CONTENT).encode("ascii")


def seal(data):
    # Never truncate an existing manifest on a failed release.
    with tempfile.TemporaryDirectory(dir=HERE) as td:
        path = os.path.join(td, "SHA256SUMS")
        with open(path, "wb") as fh:
            fh.write(data)
        os.replace(path, os.path.join(HERE, "SHA256SUMS"))


def main():
    good = True
    for s in SCRIPTS:
        b = hygiene(s)
        print("hygiene", s, "ok" if not b else b)
        good = good and not b
    if "--hygiene-only" in sys.argv:
        return 0 if good else 1
    if sys.argv[1:] not in ([], ["--seal"]):
        raise ValueError("unknown arguments")
    before = snapshot()
    create = "--seal" in sys.argv or not os.path.exists(os.path.join(HERE, "SHA256SUMS"))
    if not create and read("SHA256SUMS") != before:
        raise ValueError("SHA256SUMS mismatch")
    good = rebuild() and good
    for args in ((), ("--unpinned",)):
        ok, report = parity("verify_aero_certs.py", args)
        good = ok and good
        if ok:
            print(report.splitlines()[-1])
    ok, text = parity("mutation_tests.py")
    good = ok and good
    print(text.rstrip())
    good = parity("run_all.py", ("--hygiene-only",))[0] and good
    if good and snapshot() == before:
        if create:
            seal(before)
        good = read("SHA256SUMS") == before
        print("SHA256SUMS", len(CONTENT), "files")
    else:
        good = False
    print("RELEASE OK" if good else "RELEASE FAILED")
    return 0 if good else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError) as error:
        print("RELEASE FAILED", error)
        sys.exit(1)
