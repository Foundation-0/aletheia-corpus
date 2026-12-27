#!/usr/bin/env python3
"""Release gate. Run from any directory. Never regenerate inside the release."""
import ast
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
BANNED = {"math", "cmath", "numpy", "decimal", "random", "statistics", "time"}
BUILTINS = {"float", "complex", "round"}
SCRIPTS = ("run_all.py", "geo_engine.py", "mutation_tests.py", "verify_geo_certs.py")
CERTS = {"certs/cert%d.json" % n for n in range(1, 5)}
EXPECTED = CERTS | set(SCRIPTS) | {"README.md", "METHODS.md", "FINDINGS.md", "dual_hints.json"}


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def hygiene(path):
    tree = ast.parse(path.read_bytes(), filename=path.name)
    for node in ast.walk(tree):
        where = "%s line %s" % (path.name, getattr(node, "lineno", "?"))
        require(not isinstance(node, ast.Assert), "assert in " + where)
        if isinstance(node, ast.Constant):
            require(type(node.value).__name__ not in BUILTINS, "inexact number in " + where)
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            imports = [a.name for a in node.names]
            if isinstance(node, ast.ImportFrom):
                imports.append(node.module or "")
            banned = BANNED | BUILTINS
            if path.name == "verify_geo_certs.py":
                banned |= {"geo_engine", "mutation_tests", "run_all"}
            require(not any(n.split(".")[0] in banned for n in imports), "forbidden import in " + where)
        if isinstance(node, (ast.Attribute, ast.Name)):
            name = node.attr if isinstance(node, ast.Attribute) else node.id
            require(name not in BUILTINS | {"__import__", "import_module"}, "forbidden reference in " + where)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "getattr":
            if len(node.args) >= 2 and isinstance(node.args[1], ast.Constant):
                require(node.args[1].value not in BUILTINS, "indirect reference in " + where)
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            require(not (isinstance(node.left, ast.Constant) and isinstance(node.right, ast.Constant)),
                    "constant true division in " + where)


def validate():
    for script in SCRIPTS:
        hygiene(ROOT / script)
    files = set()
    for p in ROOT.rglob("*"):
        name = p.relative_to(ROOT).as_posix()
        require(not p.is_symlink() and (p.is_file() or name == "certs"), "unexpected entry " + name)
        if p.is_file():
            files.add(name)
    require(files == EXPECTED | {"SHA256SUMS"}, "release inventory mismatch")
    sums = "".join(hashlib.sha256((ROOT / n).read_bytes()).hexdigest()+"  "+n+"\n" for n in sorted(EXPECTED))
    require((ROOT / "SHA256SUMS").read_bytes() == sums.encode("ascii"), "SHA256SUMS mismatch")


def command(mode, script, *args, folder=ROOT):
    task = subprocess.run([sys.executable, *mode, script, *args], cwd=folder, capture_output=True, check=False)
    require(task.returncode == 0 and not task.stderr,
            script+" failed\n"+(task.stdout+task.stderr).decode("utf8", "replace"))
    return task.stdout.decode("ascii")


def stage(mode):
    validate()
    print("AST clean, SHA256SUMS %d/%d" % (len(EXPECTED), len(EXPECTED)))
    with tempfile.TemporaryDirectory() as fresh:
        for name in ("geo_engine.py", "dual_hints.json"):
            shutil.copyfile(ROOT / name, Path(fresh) / name)
        output = command(mode, "geo_engine.py", folder=fresh)
        for cert in sorted(CERTS):
            require((Path(fresh) / cert).read_bytes() == (ROOT / cert).read_bytes(), "regeneration changed " + cert)
        print(output, end="")
    proof = command(mode, "verify_geo_certs.py")
    require("verdict ACCEPT 4/4 pinned" in proof, "missing proof result")
    print(proof, end="")
    tests = command(mode, "mutation_tests.py")
    result = re.search(r"^pinned (\d+)/(\d+) unpinned (\d+)/(\d+)$", tests, re.MULTILINE)
    require(result and len(set(result.groups())) == 1 and int(result[1]) >= 180, "mutation coverage")
    print(tests, end="")
    validate()


def main():
    if len(sys.argv) == 3 and sys.argv[1] == "--stage":
        stage(MODES[int(sys.argv[2])])
        return
    require(len(sys.argv) == 1, "usage: python3 -I -B run_all.py")
    validate()
    reference = None
    for i, mode in enumerate(MODES):
        output = command(mode, "run_all.py", "--stage", str(i))
        if i == 0:
            reference = output
            print(output, end="")
        require(output == reference, "mode divergence " + repr(mode))
        print("PASS", *mode, flush=True)
    print("PASS byte-identical regeneration and three-mode parity")


if __name__ == "__main__":
    main()
