"""One-command audit: static scan, division audit, rebuild, three-mode parity.

Every job is independent and they run side by side.
Usage: python3 -I -B run_all.py
"""
import ast
import filecmp
import importlib.machinery
import os
import subprocess
import sys
import tempfile
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
STDLIB = {"argparse", "ast", "builtins", "fractions", "hashlib", "importlib", "json", "math",
          "multiprocessing", "os", "random", "re", "subprocess", "sys", "tempfile", "filecmp"}
BANNED = {"float", "complex", "sqrt", "exp", "log", "sin", "cos", "pow", "fsum",
          "hypot", "limit_denominator", "from_float", "truediv"}


def sources(bad):
    for base, dirs, files in os.walk(HERE):
        if "__pycache__" in dirs or any(f.endswith((".pyc", ".pyo")) for f in files):
            bad.append("bytecode cache under " + os.path.relpath(base, HERE))
        for f in sorted(files):
            if f.endswith(".py"):
                yield os.path.join(base, f)


def static_scan():
    bad = []
    for path in sources(bad):
        rel = os.path.relpath(path, HERE)
        with open(path, encoding="ascii") as fh:
            tree = ast.parse(fh.read())
        for node in ast.walk(tree):
            line = getattr(node, "lineno", 0)
            if isinstance(node, ast.Assert):
                bad.append("%s:%d bare assert" % (rel, line))
            if isinstance(node, ast.Constant) and type(node.value).__name__ in {"float", "complex"}:
                bad.append("%s:%d float literal" % (rel, line))
            if isinstance(node, ast.Name) and node.id in BANNED:
                bad.append("%s:%d banned name %s" % (rel, line, node.id))
            if isinstance(node, ast.alias) and node.name in BANNED:
                bad.append("%s:%d banned import %s" % (rel, line, node.name))
            if isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
                bad.append("%s:%d uninstrumented division" % (rel, line))
            if isinstance(node, ast.Attribute) and node.attr in BANNED:
                bad.append("%s:%d banned function %s" % (rel, line, node.attr))
            names = []
            if isinstance(node, ast.Import):
                names = [a.name for a in node.names]
                if "math" in names:
                    bad.append("%s:%d only from math import isqrt allowed" % (rel, line))
            elif isinstance(node, ast.ImportFrom) and node.level and rel == "verify_hydro_certs.py":
                bad.append("%s:%d relative checker import" % (rel, line))
            elif isinstance(node, ast.ImportFrom) and node.level == 0:
                names = [node.module]
                if node.module == "math" and [a.name for a in node.names] != ["isqrt"]:
                    bad.append("%s:%d math import beyond isqrt" % (rel, line))
            for n in names:
                top = n.split(".")[0]
                local = {"hydro_cert_q", "verify_hydro_certs"}
                if rel == "verify_hydro_certs.py":
                    local = set()
                if top not in STDLIB | local:
                    bad.append("%s:%d import %s" % (rel, line, n))
    return bad


# ---- runtime audit: every '/' is replaced by a checked division ------------
def exact_div(a, b):
    if type(a) not in (int, Fraction) or type(b) not in (int, Fraction) or (
            type(a) is int and type(b) is int):
        raise TypeError("inexact division: %r / %r" % (a, b))
    return a / b


class CheckDiv(ast.NodeTransformer):
    def visit_BinOp(self, node):
        self.generic_visit(node)
        if isinstance(node.op, ast.Div):
            call = ast.Call(ast.Name("__exact_div__", ast.Load()), [node.left, node.right], [])
            return ast.copy_location(call, node)
        return node


class AuditLoader(importlib.machinery.SourceFileLoader):
    def path_stats(self, path):
        raise OSError("bytecode caches are never used")

    def source_to_code(self, data, path, *args, **kwargs):
        tree = ast.fix_missing_locations(CheckDiv().visit(ast.parse(data)))
        return compile(tree, path, "exec")


def division_audit(what):
    import builtins
    builtins.__exact_div__ = exact_div
    hook = importlib.machinery.FileFinder.path_hook((AuditLoader, [".py"]))
    sys.path_hooks.insert(0, lambda p: hook(p) if p.startswith(HERE) else no_hook())
    sys.path_importer_cache.clear()
    sys.path.insert(0, HERE)
    if what == "checker":
        import verify_hydro_certs
        if not isinstance(verify_hydro_certs.__loader__, AuditLoader):
            raise RuntimeError("checker audit loader inactive")
        verify_hydro_certs.main([])
    else:
        from hydro_cert_q import certs, engine
        if not isinstance(engine.__loader__, AuditLoader):
            raise RuntimeError("audit loader inactive")
        for build in certs.BUILDERS.values():
            certs.dumps(build())


def no_hook():
    raise ImportError


def tail(text, tag):
    return [ln for ln in text.splitlines() if ln.startswith(tag)]


def main():
    fail = static_scan()
    print("static scan: %s" % ("clean" if not fail else "; ".join(fail)))
    jobs = {}

    def start(key, flags, *cmd):
        jobs[key] = subprocess.Popen([sys.executable, *flags, *cmd], cwd=HERE, text=True,
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    with tempfile.TemporaryDirectory() as tmp:
        builds = []
        for i, flags in enumerate(MODES):
            path = os.path.join(tmp, str(i))
            builds.append(path)
            os.mkdir(path)
            start(("rebuild", flags), flags, "generate_certs.py", path)
            start(("verify", flags), flags, "verify_hydro_certs.py")
            start(("unpinned", flags), flags, "verify_hydro_certs.py", "--unpinned")
            start(("mutate", flags), flags, "mutation_tests.py", "--jobs", "3")
        for what in ("checker", "generator"):
            start(("audit", what), MODES[0], "run_all.py", "--audit", what)
        out = {k: (p.communicate()[0], p.returncode) for k, p in jobs.items()}
        names = sorted(os.listdir(os.path.join(HERE, "certs")))
        equal = all(sorted(os.listdir(path)) == names and all(filecmp.cmp(
            os.path.join(path, n), os.path.join(HERE, "certs", n), shallow=False)
            for n in names) for path in builds)
    for key, (text, code) in out.items():
        if code != 0:
            fail.append("%s exited %d: %s" % (key, code, text[-400:]))
    if not equal:
        fail.append("rebuilt certificates differ")
    print("rebuild byte-identical: %s" % equal)
    print("division audit: checker %s, generator %s" % tuple(
        "exact" if out[("audit", w)][1] == 0 else "FAILED" for w in ("checker", "generator")))
    for job, tags in (("verify", ("VERIFICATION DIGEST",)),
                      ("mutate", ("MUTANTS KILLED", "SUITE DIGEST"))):
        seen = set()
        for flags in MODES:
            output = out[(job, flags)][0]
            lines = [ln for t in tags for ln in tail(output, t)]
            if any(len(tail(output, t)) != 1 for t in tags):
                fail.append("missing or duplicate result for %s %s" % (job, flags))
            if job == "verify" and output != out[("unpinned", flags)][0]:
                fail.append("unpinned output differs for %s" % (flags,))
            print("%-18s %s" % (" ".join(flags), " | ".join(lines)))
            seen.add(output)
        if len(seen) != 1:
            fail.append("%s output differs between modes" % job)
    print("ALL CHECKS PASS" if not fail else "FAILURES:\n" + "\n".join(fail))
    return 1 if fail else 0


if __name__ == "__main__":
    if sys.argv[1:2] == ["--audit"]:
        division_audit(sys.argv[2])
    else:
        sys.exit(main())
