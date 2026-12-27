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
STANDARD = {"json", "os", "sys", "fractions"}
ALLOWED = {EXACT[0]: STANDARD, EXACT[1]: STANDARD | {"hashlib", "re", "operator"}}
BANNED = {"float", "complex", "round", "pow", "eval", "__import__", "math", "cmath"}
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))


def fail(msg):
    raise AssertionError(msg)


def tree(name):
    with open(os.path.join(HERE, name), encoding="utf-8") as fh:
        return ast.parse(fh.read())


def audit():
    actual = {os.path.relpath(os.path.join(root, f), HERE)
              for root, _, files in os.walk(HERE) for f in files if f.endswith(".py")}
    if actual != set(SOURCES):
        fail("unexpected Python source set")
    for name in SOURCES:
        for node in ast.walk(tree(name)):
            where = name + " line %d" % getattr(node, "lineno", 0)
            if isinstance(node, ast.Assert):
                fail(name + ": assert statement at line %d" % node.lineno)
            if isinstance(node, ast.Constant) and type(node.value).__name__ in {"float", "complex"}:
                fail(name + ": float literal at line %d" % node.lineno)
            if isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div):
                fail(where + ": true division")
            if isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Pow):
                e = node.right if isinstance(node, ast.BinOp) else node.value
                if not (isinstance(e, ast.Constant) and isinstance(e.value, int) and e.value >= 0):
                    fail(where + ": exponent is not a non-negative integer literal")
            if isinstance(node, (ast.Name, ast.Attribute)):
                word = node.id if isinstance(node, ast.Name) else node.attr
                if word in BANNED or (word == "exec" and name != "mutation_tests.py"):
                    fail(where + ": banned name " + word)
            if isinstance(node, (ast.Import, ast.ImportFrom)):
                mods = [a.name for a in node.names] if isinstance(node, ast.Import) else [node.module]
                if (getattr(node, "level", 0) or any(m.split(".")[0] in BANNED for m in mods)
                        or (name in EXACT and not set(mods) <= ALLOWED[name])):
                    fail(where + ": import outside the allow list")
    bodies = []
    for name in EXACT:
        bodies.append({ast.dump(ast.Module(f.body, [])) for f in ast.walk(tree(name)) if isinstance(f, ast.FunctionDef)})
    if bodies[0] & bodies[1]:
        fail("generator and checker share a function body")
    print("audit: no floating arithmetic, true division, asserts, cross-imports or shared function bodies")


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
    lines = outs[0].splitlines()
    # Recompute the internal digest over the report, independently of stdout parity.
    trailer = 2 if script == "verify_electro_certs.py" else 4
    digest = hashlib.sha256(b"\n".join(lines[:-trailer])).hexdigest()
    if lines[-1] != ("DIGEST " + digest).encode("ascii"):
        fail(script + ": report digest mismatch")
    label = script + (" --unpinned" if "--unpinned" in extra else "")
    print("%s: identical output in 3 modes, sha256 %s" % (label, hashlib.sha256(outs[0]).hexdigest()))
    print("  " + "\n  ".join(line.decode("ascii") for line in lines[-trailer:]))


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
            if name in listed:
                fail("duplicate SHA256SUMS entry: " + name)
            listed[name] = digest
    present = []
    for base, dirs, files in os.walk(HERE):
        if "__pycache__" in dirs or any(f.endswith((".pyc", ".pyo")) for f in files):
            fail("bytecode cache present")
        if any(os.path.islink(os.path.join(base, n)) for n in dirs + files):
            fail("symbolic link in deliverable")
        present += [os.path.relpath(os.path.join(base, f), HERE) for f in files]
    present.remove("SHA256SUMS")
    if sorted(present) != sorted(listed):
        fail("SHA256SUMS does not cover exactly the deliverable files")
    for name, digest in listed.items():
        with open(os.path.join(HERE, name), "rb") as fh:
            data = fh.read()
            if b"/" + b"home/" in data:
                fail("absolute home path in " + name)
            if hashlib.sha256(data).hexdigest() != digest:
                fail("checksum mismatch: " + name)
    print("SHA256SUMS: %d files match, nothing missing" % len(listed))


def main():
    audit()
    sums()
    rebuild()
    three_modes("verify_electro_certs.py", [])
    three_modes("verify_electro_certs.py", ["--unpinned"])
    three_modes("mutation_tests.py", ["--workers", str(max(1, ((os.cpu_count() or 2) - 1) // 3))])
    sums()
    print("ALL PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
