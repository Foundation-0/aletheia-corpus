#!/usr/bin/env python3
"""Full reproduction: source audit, byte-identical rebuild, checker and mutation
suite in three interpreter modes, checksum list.  Exit status 0 means all passed.

Usage:  python3 -I -B run_all.py
"""
import ast
import hashlib
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
SOURCES = ("electro_engine.py", "verify_electro_certs.py", "mutation_tests.py", "run_all.py")
EXACT = SOURCES[:2]
ALLOWED = {"hashlib", "json", "os", "re", "sys", "fractions", "operator"}
BANNED = {"float", "complex", "round", "pow", "eval", "exec", "__import__"}
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))


def fail(msg):
    raise AssertionError(msg)


def tree(name):
    with open(os.path.join(HERE, name), encoding="utf-8") as fh:
        return ast.parse(fh.read())


def audit():
    for name in SOURCES:
        for node in ast.walk(tree(name)):
            if isinstance(node, ast.Assert):
                fail(name + ": assert statement at line %d" % node.lineno)
            if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
                fail(name + ": float literal at line %d" % node.lineno)
    for name in EXACT:
        for node in ast.walk(tree(name)):
            where = name + " line %d" % getattr(node, "lineno", 0)
            if isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div):
                fail(where + ": true division (int/int would be a float)")
            if isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Pow):
                e = node.right if isinstance(node, ast.BinOp) else node.value
                if not (isinstance(e, ast.Constant) and isinstance(e.value, int) and e.value >= 0):
                    fail(where + ": exponent is not a non-negative integer literal")
            if isinstance(node, ast.Name) and node.id in BANNED:
                fail(where + ": banned name " + node.id)
            if isinstance(node, (ast.Import, ast.ImportFrom)):
                mods = [a.name for a in node.names] if isinstance(node, ast.Import) else [node.module]
                if not set(mods) <= ALLOWED:
                    fail(where + ": import outside the allow list")
    bodies = []
    for name in EXACT:
        bodies.append({ast.dump(ast.Module(f.body, [])) for f in ast.walk(tree(name)) if isinstance(f, ast.FunctionDef)})
    if bodies[0] & bodies[1]:
        fail("generator and checker share a function body")
    print("audit: no floats, no true division, no asserts, no shared function bodies")


def start(args):
    env = dict(os.environ, CUDA_VISIBLE_DEVICES="")
    return subprocess.Popen([sys.executable] + list(args), cwd=HERE, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)


def finish(proc, what):
    out, err = proc.communicate()
    if proc.returncode != 0 or err:
        sys.stdout.write((out + err).decode("utf-8", "replace")[-3000:])
        fail(what + " failed")
    return out


def three_modes(script, extra):
    procs = [start(list(m) + [script] + extra) for m in MODES]
    outs = [finish(p, script + " " + " ".join(m)) for p, m in zip(procs, MODES)]
    if len(set(outs)) != 1:
        fail(script + ": output differs between interpreter modes")
    print("%s: identical output in 3 modes, sha256 %s" % (script, hashlib.sha256(outs[0]).hexdigest()))
    print("  " + "\n  ".join(outs[0].decode("ascii").strip().split("\n")[-4:]))


def rebuild():
    with tempfile.TemporaryDirectory() as tmp:
        finish(start(["-I", "-B", "electro_engine.py", tmp]), "rebuild")
        names = sorted(os.listdir(os.path.join(HERE, "certs")))
        if names != sorted(os.listdir(tmp)):
            fail("rebuild: file set differs")
        for n in names:
            with open(os.path.join(tmp, n), "rb") as a, open(os.path.join(HERE, "certs", n), "rb") as b:
                if a.read() != b.read():
                    fail("rebuild: " + n + " differs")
    found = finish(start(["-I", "-B", "electro_engine.py", "--search"]), "search").decode("ascii").strip()
    space = {k.targets[0].id: ast.literal_eval(k.value) for k in tree("electro_engine.py").body
             if isinstance(k, ast.Assign) and getattr(k.targets[0], "id", "").startswith("CRIT_")}
    if ast.literal_eval(found) != space:
        fail("search does not reproduce the stored critical values")
    print("rebuild: 4 certificates byte-identical; critical values reproduced")


def sums():
    listed = {}
    with open(os.path.join(HERE, "SHA256SUMS"), encoding="ascii") as fh:
        for line in fh:
            digest, name = line.rstrip("\n").split("  ", 1)
            listed[name] = digest
    present = []
    for base, dirs, files in os.walk(HERE):
        if "__pycache__" in dirs:
            fail("__pycache__ present")
        present += [os.path.relpath(os.path.join(base, f), HERE) for f in files]
    present.remove("SHA256SUMS")
    if sorted(present) != sorted(listed):
        fail("SHA256SUMS does not cover exactly the deliverable files")
    for name, digest in listed.items():
        with open(os.path.join(HERE, name), "rb") as fh:
            if hashlib.sha256(fh.read()).hexdigest() != digest:
                fail("checksum mismatch: " + name)
    print("SHA256SUMS: %d files match, nothing missing" % len(listed))


def main():
    audit()
    sums()
    rebuild()
    three_modes("verify_electro_certs.py", [])
    three_modes("mutation_tests.py", ["--workers", str(max(1, ((os.cpu_count() or 2) - 1) // 3))])
    print("ALL PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
