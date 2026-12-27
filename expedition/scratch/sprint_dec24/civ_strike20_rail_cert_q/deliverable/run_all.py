"""Release runner: hygiene, exact-division trap, three interpreter modes, mutation suite, checksums.

usage: python3 -I -B run_all.py          verify the sealed release
       python3 -I -B run_all.py --seal   rebuild certificates and rewrite SHA256SUMS first"""
import ast
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CODE = ("rail_engine.py", "verify_rail_certs.py", "mutation_tests.py", "run_all.py")
CERTS = ("cert1_blindness_trap.json", "cert2_cliffs.json", "cert3_envelope.json", "cert4_floor.json", "pins.json")
BANNED = {"math", "cmath", "numpy", "decimal", "random", "statistics", "time"}
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))


def hygiene():
    bad = []
    for name in CODE:
        with open(os.path.join(HERE, name)) as fh:
            tree = ast.parse(fh.read())
        for n in ast.walk(tree):
            where = "%s:%s" % (name, getattr(n, "lineno", "?"))
            if isinstance(n, ast.Assert):
                bad.append(where + " bare assert")
            elif isinstance(n, ast.Constant) and type(n.value).__name__ in ("float", "complex"):
                bad.append(where + " inexact literal")
            elif isinstance(n, ast.Name) and n.id in ("float", "complex", "round"):
                bad.append(where + " " + n.id)
            elif isinstance(n, ast.Attribute) and n.attr in ("float", "complex", "round"):
                bad.append(where + " " + n.attr)
            elif isinstance(n, ast.Name) and n.id == "__import__":
                bad.append(where + " dynamic import")
            elif isinstance(n, ast.AugAssign) and isinstance(n.op, ast.Div):
                bad.append(where + " augmented true division")
            elif isinstance(n, ast.BinOp) and isinstance(n.op, ast.Div) and all(
                    isinstance(op, ast.Constant) for op in (n.left, n.right)):
                bad.append(where + " literal true division")
            elif isinstance(n, ast.BinOp) and isinstance(n.op, ast.Pow) and isinstance(n.right, ast.UnaryOp):
                bad.append(where + " signed exponent")
            elif isinstance(n, (ast.Import, ast.ImportFrom)):
                mods = [a.name for a in n.names] if isinstance(n, ast.Import) else [n.module or ""]
                if isinstance(n, ast.ImportFrom) and n.module == "builtins":
                    if any(a.name in ("float", "complex", "round") for a in n.names):
                        bad.append(where + " inexact builtin")
                for m in mods:
                    if m.split(".")[0] in BANNED:
                        bad.append(where + " import " + m)
                    if name == "verify_rail_certs.py" and m not in {"fractions", "functools", "hashlib", "json", "os", "sys", "multiprocessing"}:
                        bad.append(where + " verifier shares code")
    return bad


class TrapDiv(ast.NodeTransformer):
    """a / b becomes _div(a, b), which refuses int/int (the only way these files could create a float)"""

    def visit_BinOp(self, n):
        self.generic_visit(n)
        if isinstance(n.op, ast.Div):
            return ast.copy_location(ast.Call(ast.Name("_div", ast.Load()), [n.left, n.right], []), n)
        return n

    def visit_AugAssign(self, n):
        self.generic_visit(n)
        if isinstance(n.op, ast.Div):
            raise SystemExit("augmented true division is not allowed")
        return n


def division_trap():
    count = [0]

    def _div(a, b):
        count[0] += 1
        if type(a) is int and type(b) is int:
            raise SystemExit("int/int true division would create an inexact number")
        if type(a).__name__ not in ("int", "Fraction") or type(b).__name__ not in ("int", "Fraction"):
            raise SystemExit("inexact operand in division")
        return a / b
    space = {}
    for name in CODE[:2]:
        with open(os.path.join(HERE, name)) as fh:
            tree = ast.fix_missing_locations(TrapDiv().visit(ast.parse(fh.read())))
        env = {"_div": _div, "__name__": "trapped", "__file__": os.path.join(HERE, name)}
        exec(compile(tree, name, "exec"), env)
        space[name] = env
    E, V = space[CODE[0]], space[CODE[1]]
    E["enc"](E["cert1"]())
    E["enc"](E["cell3"](tuple(E["split"](E["BOX"][k])[0] for k in ("mu", "q", "m"))))
    d = V["load"](os.path.join(HERE, "certs"))
    V["_verify_slice"](d, d["pins"], shard=(0, 128))
    return count[0]


def sha(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def manifest():
    names = sorted(list(CODE) + ["certs/" + c for c in CERTS] + ["FINDINGS.md", "README.md"])
    found = set()
    for base, directories, files in os.walk(HERE):
        for n in directories + files:
            if os.path.islink(os.path.join(base, n)):
                raise SystemExit("symbolic link in release: " + n)
        for n in files:
            found.add(os.path.relpath(os.path.join(base, n), HERE))
    diff = (found - {"SHA256SUMS"}) ^ set(names)
    if diff:
        raise SystemExit("unexpected or missing release files: " + ", ".join(sorted(diff)))
    return "".join("%s  %s\n" % (sha(os.path.join(HERE, n)), n) for n in names)


def pycache():
    return [r for r, _, _ in os.walk(HERE) if os.path.basename(r) == "__pycache__"]


def spawn(args, jobs):
    env = dict(os.environ, RAILCERT_JOBS=str(jobs))
    return subprocess.Popen([sys.executable] + args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            env=env, text=True, cwd=HERE)


def main():
    path = lambda n: os.path.join(HERE, n)
    fails = []

    def report(name, ok, note=""):
        print("%-46s %s%s" % (name, "PASS" if ok else "FAIL", " (" + note + ")" if note else ""), flush=True)
        if not ok:
            fails.append(name)
    bad = hygiene()
    report("AST hygiene", not bad, "; ".join(bad))
    if bad:
        return 1
    if sys.argv[1:] not in ([], ["--seal"]):
        raise SystemExit("usage: run_all.py [--seal]")
    seal = "--seal" in sys.argv[1:]
    if seal:
        p = spawn(["-I", "-B", path(CODE[0])], min(12, os.cpu_count() or 1))
        out = p.communicate()[0]
        if p.returncode:
            print(out)
            return 1
    initial = manifest()
    if not seal:
        with open(path("SHA256SUMS"), "rb") as fh:
            report("SHA256SUMS", fh.read() == initial.encode())
        if fails:
            return 1
    jobs = max(1, (os.cpu_count() or 4) // 8)
    tmp = tempfile.mkdtemp(prefix="railcert_")
    pending = []
    try:
        for program, workers in ((CODE[2], 2 * jobs), (CODE[0], jobs), (CODE[1], jobs)):
            for i, mode in enumerate(MODES):
                args = list(mode) + [path(program)]
                if program == CODE[2]:
                    args.append("--paired")
                if program == CODE[0]:
                    args.append(os.path.join(tmp, str(i)))
                pending.append((program, mode, i, spawn(args, workers)))
        report("exact division trap", True, "%d sampled divisions" % division_trap())
        outputs = {name: [] for name in CODE[:3]}
        for program, mode, i, proc in pending:
            log = proc.communicate()[0]
            outputs[program].append(log)
            ok = proc.returncode == 0
            tag = program
            if program == CODE[0]:
                folder = os.path.join(tmp, str(i))
                ok = ok and set(os.listdir(folder)) == set(CERTS) and all(
                    sha(os.path.join(folder, c)) == sha(path("certs/" + c)) for c in CERTS)
                tag = "byte-identical rebuild"
            report("%s [%s]" % (tag, " ".join(mode)), ok, "" if ok else log[-600:])
        for name, logs in outputs.items():
            report(name + " three-mode output parity", len(set(logs)) == 1 and bool(logs[0]))
            print(logs[0], end="")
    finally:
        for _, _, _, proc in pending:
            if proc.poll() is None:
                proc.terminate()
                proc.wait()
        shutil.rmtree(tmp)
    report("unchanged release contents", manifest() == initial)
    left = pycache()
    report("no __pycache__ left behind", not left, ", ".join(os.path.relpath(x, HERE) for x in left))
    if seal and not fails:
        with open(path("SHA256SUMS"), "wb") as fh:
            fh.write(initial.encode())
        print("sealed SHA256SUMS")
    print("RESULT: " + ("ALL PASS" if not fails else "FAILED: " + ", ".join(fails)))
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
