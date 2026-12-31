"""Verify the file inventory, exact arithmetic, and live mutation evidence."""

import argparse
import ast
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile


SOURCES = ("verify_glennie_slot.py", "independent_oracle.py", "mutate_glennie_slot.py", "verify_bundle.py")
INPUTS = ("README.md", "MANUSCRIPT.md", "CERTIFICATES.json", *SOURCES)
RECEIPT = "BUNDLE_RECEIPT.json"
MANIFEST = "SHA256SUMS.txt"
SEALED = tuple(sorted((*INPUTS, RECEIPT)))
FILES = frozenset((*SEALED, MANIFEST))
EXACT_MATH = {"isqrt", "gcd", "lcm", "comb", "perm", "factorial"}
MODULES = {"argparse", "ast", "collections", "concurrent.futures", "fractions", "hashlib",
           "itertools", "json", "math", "os", "pathlib", "re", "shutil", "stat", "subprocess",
           "sys", "tempfile"}
FORBIDDEN = {"float", "complex", "Float", "eval", "exec", "getattr", "setattr", "delattr",
             "hasattr", "__import__", "importlib", "builtins", "__builtins__", "numpy", "scipy",
             "sympy", "decimal", "statistics", "compile", "globals", "locals", "vars",
             "__dict__", "__getattribute__", "__getattr__", "__subclasses__", "__code__",
             "__globals__", "__class__", "__mro__", "__loader__", "__spec__", "modules",
             "literal_eval", "load_module", "run_module", "run_path"}


class InvalidBundle(Exception):
    pass


def require(condition, explanation):
    if not condition:
        raise InvalidBundle(explanation)


def walk_root(argument):
    # Preserve the original order of components, including any component before '..'.
    raw = os.path.join(os.getcwd(), os.fspath(argument))
    cursor = os.sep
    for component in raw.split(os.sep):
        if component:
            cursor = os.path.join(cursor, component)
        require(stat.S_ISDIR(os.lstat(cursor).st_mode), "root contains a symlink or non-directory")
    return raw


def temporary_guard(raw_root):
    root = Path(raw_root).resolve(strict=True)
    configured = os.environ.get("TMPDIR")
    if configured:
        raw_tmp = os.path.join(os.getcwd(), configured)
        lexical_tmp = Path(os.path.abspath(raw_tmp))
        for candidate in (lexical_tmp, Path(raw_tmp).resolve()):
            require(not candidate.is_relative_to(root), "TMPDIR is inside the root")
    require(not Path(tempfile.gettempdir()).resolve().is_relative_to(root),
            "temporary directory is inside the root")


def inventory(raw_root, allow_unsealed):
    expected = set(INPUTS) if allow_unsealed else FILES
    names = {entry.name for entry in os.scandir(raw_root)}
    require(expected <= names <= FILES, "bundle file inventory differs")
    # The parent chain has already been checked on the unresolved spelling of the root.
    for name in sorted(names):
        path = os.path.join(raw_root, name)
        require(stat.S_ISREG(os.lstat(path).st_mode), f"bundle file is not regular: {name}")
    payloads = {}
    for name in sorted(names):
        with open(os.path.join(raw_root, name), "rb") as stream:
            payloads[name] = stream.read()
    return payloads


def exact_source(contents, name):
    try:
        tree = ast.parse(contents, filename=name)
    except (SyntaxError, ValueError) as error:
        raise InvalidBundle(f"AST syntax in {name}") from error
    nodes = tuple(ast.walk(tree))
    math_modules = set()
    for node in nodes:
        if isinstance(node, ast.Import):
            for alias in node.names:
                require(alias.name in MODULES and (alias.asname or "") not in FORBIDDEN,
                        f"AST import in {name}")
                if alias.name == "math":
                    math_modules.add(alias.asname or "math")
        elif isinstance(node, ast.ImportFrom):
            require(node.level == 0 and node.module in MODULES, f"AST import in {name}")
            for alias in node.names:
                require(alias.name != "*" and alias.name not in FORBIDDEN
                        and (alias.asname or "") not in FORBIDDEN, f"AST import member in {name}")
                if node.module == "math":
                    require(alias.name in EXACT_MATH, f"AST math member in {name}")

    math_receivers = set()
    for node in nodes:
        if isinstance(node, ast.Attribute):
            require(node.attr not in FORBIDDEN, f"AST attribute in {name}")
            if isinstance(node.value, ast.Name) and node.value.id in math_modules | {"math"}:
                require(node.attr in EXACT_MATH and isinstance(node.ctx, ast.Load),
                        f"AST math member in {name}")
                math_receivers.add(node.value)

    for node in nodes:
        if isinstance(node, ast.Constant):
            require(type(node.value) in {int, str, bytes, bool, type(None)}, f"AST literal in {name}")
        elif isinstance(node, ast.Name):
            require(node.id not in FORBIDDEN, f"AST name in {name}")
            require(node.id not in math_modules | {"math"} or node in math_receivers,
                    f"AST math module reference in {name}")
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.arg)):
            identifier = node.arg if isinstance(node, ast.arg) else node.name
            require(identifier not in FORBIDDEN, f"AST binding in {name}")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
            require(node.func.attr not in {"__reduce__", "__reduce_ex__"}, f"AST dispatch in {name}")
        elif isinstance(node, ast.Assert):
            raise InvalidBundle(f"AST optimization-sensitive assertion in {name}")
        elif isinstance(node, ast.Div):
            raise InvalidBundle(f"AST true division in {name}")


def manifest_for(payloads):
    return b"".join(f"{sha256(payloads[name]).hexdigest()}  {name}\n".encode("ascii") for name in SEALED)


def check_manifest(payloads, skip_hashes):
    if MANIFEST not in payloads:
        return
    raw = payloads[MANIFEST]
    pattern = rb"[0-9a-f]{64}  ([A-Za-z0-9_.]+)\n"
    lines = raw.splitlines(keepends=True)
    require(len(lines) == 8, "manifest format or entry count")
    matches = [re.fullmatch(pattern, line) for line in lines]
    require(all(matches), "manifest format or entry count")
    names = tuple(match[1].decode("ascii") for match in matches)
    require(names == SEALED, "manifest filenames, order or coverage")
    if not skip_hashes:
        require(raw == manifest_for(payloads), "manifest digest mismatch")


def guarded_payloads(argument, allow_unsealed, skip_hashes):
    raw = walk_root(argument)
    payloads = inventory(raw, allow_unsealed)
    temporary_guard(raw)
    check_manifest(payloads, skip_hashes)
    for name in SOURCES:
        exact_source(payloads[name], name)
    return Path(raw).resolve(strict=True), payloads


def child(root, name, *options):
    flags = ["-I", "-B", "-W", "error", *(["-O"] * sys.flags.optimize)]
    command = [sys.executable, *flags, str(root.joinpath(name)), "--root", str(root), *options]
    result = subprocess.run(command, capture_output=True, timeout=120, check=False)
    require(result.returncode == 0 and not result.stderr,
            f"{name} exited {result.returncode}: {result.stderr.decode('utf-8', errors='replace').strip()}")
    return result.stdout


def run_checks(root, writing):
    primary = child(root, SOURCES[0], *(["--unsealed"] if writing else []))
    oracle = child(root, SOURCES[1], *(["--unsealed"] if writing else []))
    require(primary == b"PASS sparse Hermitian matrices\n", "unexpected primary output")
    require(oracle == b"PASS cyclic Albert coordinates\n", "unexpected oracle output")
    trials = json.loads(child(root, SOURCES[2], *(["--unsealed"] if writing else [])))
    require(trials["semantic_pairs"] >= 12 and trials["semantic_mutants"] == 2 * trials["semantic_pairs"]
            and trials["semantic_kills"] == trials["semantic_mutants"] and trials["survivors"] == 0,
            "semantic mutation coverage")
    require(trials["certificate_cases"] >= 12
            and trials["certificate_rejections"] == 2 * trials["certificate_cases"], "certificate coverage")
    require(trials["crash_controls"] >= 12 and trials["crash_as_kill"] == 0
            and trials["certificate_stage_crashes"] >= 2, "crash classification")
    require(trials["guard_cases"] >= 8 and trials["guard_rejections"] == 4 * trials["guard_cases"],
            "entrypoint guard coverage")
    return trials


def check_inputs(root, payloads, writing):
    if FILES <= payloads.keys():
        return run_checks(root, writing)
    # On a first write, give the child entrypoints a complete temporary inventory.
    staged = {**payloads, RECEIPT: b"{}\n"}
    staged[MANIFEST] = manifest_for(staged)
    with tempfile.TemporaryDirectory(prefix="glennie-bootstrap-") as directory:
        copy = Path(directory)
        for name, data in staged.items():
            copy.joinpath(name).write_bytes(data)
        return run_checks(copy, False)


def stdout_bytes(trials):
    return (
        "PASS Albert algebra | 14 variables | 8 trace monomials | 4/27 sharp\n"
        "PASS 2 exact engines | 6 saturation witnesses | 3 rational slice witnesses\n"
        f"PASS {trials['semantic_kills']}/{trials['semantic_mutants']} semantic mutants"
        f" | {trials['certificate_rejections']} certificate rejections"
        f" | {trials['crash_controls']} crash controls | crash_as_kill={trials['crash_as_kill']}\n"
        f"PASS {trials['guard_rejections']} guard rejections | 8 SHA-256 entries\n"
    ).encode("ascii")


def make_receipt(trials, stdout):
    return {"schema": 1, "files": sorted(FILES), "manifest_entries": len(SEALED),
            "arithmetic": "exact integers and rationals",
            "engines": ["sparse Hermitian matrices", "cyclic Albert coordinates"],
            "algebra": {"octonion_basis": 8, "albert_basis": 27, "jordan_polarizations": 3654},
            "mixing_slot": {"variables": 14, "Q_monomials": 8, "G8_monomials": 144, "R_monomials": 920,
                            "G8_trace": "0", "Q": "Tr(R) = Tr(C Jordan G8)/6",
                            "bound": "4/27", "square_groups": 5,
                            "saturation_witnesses": 6, "rational_slice_witnesses": 3,
                            "oracle_grid_points": 27},
            "stdout_sha256": sha256(stdout).hexdigest(), "trials": trials}


def save(root, artifacts):
    # Each file is staged on the destination filesystem before replacement.
    with tempfile.TemporaryDirectory(prefix=".write-", dir=root) as directory:
        stage = Path(directory)
        for name, contents in artifacts.items():
            (stage.joinpath(name)).write_bytes(contents)
        for name in artifacts:
            os.replace(stage.joinpath(name), root.joinpath(name))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--guard-only", action="store_true", help=argparse.SUPPRESS)
    cli.add_argument("--unsealed", action="store_true", help=argparse.SUPPRESS)
    cli.add_argument("--root", default=Path(__file__).parent)
    opts = cli.parse_args()
    if opts.unsealed and not opts.guard_only:
        cli.error("--unsealed requires --guard-only")
    try:
        root, payloads = guarded_payloads(opts.root, opts.write, opts.write or opts.unsealed)
        if opts.guard_only:
            return 0
        trials = check_inputs(root, payloads, opts.write)
        output = stdout_bytes(trials)
        receipt = (json.dumps(make_receipt(trials, output), sort_keys=True, indent=2) + "\n").encode("ascii")
        final = {**payloads, RECEIPT: receipt}
        final[MANIFEST] = manifest_for(final)
        require(inventory(str(root), opts.write) == payloads, "bundle changed during verification")
        if opts.write:
            save(root, {RECEIPT: receipt, MANIFEST: final[MANIFEST]})
        else:
            require(payloads[RECEIPT] == receipt, "receipt differs from live results")
        require(inventory(str(root), False) == final, "seal differs from verified payloads")
    except (InvalidBundle, OSError, ValueError, TypeError, RuntimeError, KeyError, subprocess.TimeoutExpired) as error:
        print(f"GUARD REJECT {error}", file=sys.stderr)
        return 4
    sys.stdout.buffer.write(output)
    return 0


if __name__ == "__main__":
    sys.exit(main())
