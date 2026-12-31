"""Replay the proof checks, reject unsafe inputs and verify the public bundle."""
import argparse
import ast
import hashlib
import json
import os
import re
import stat
import subprocess
import sys
import tempfile
from pathlib import Path


PRIMARY = "verify_krawtchouk_2adic.py"
ORACLE = "independent_oracle.py"
MUTATOR = "mutate_krawtchouk_2adic.py"
CHECKER = "verify_bundle.py"
SOURCES = (PRIMARY, ORACLE, MUTATOR, CHECKER)
AUTHORED = (*SOURCES, "README.md", "MANUSCRIPT.md")
CERTIFICATE = "CERTIFICATES.json"
RECEIPT = "BUNDLE_RECEIPT.json"
MANIFEST = "SHA256SUMS.txt"
COVERED = frozenset((*AUTHORED, CERTIFICATE, RECEIPT))
PUBLIC_FILES = COVERED | {MANIFEST}

MATH_COVERAGE = {
    "both_even": 1152, "box_triples": 93665, "box_zeros": 1184, "even_baseline": 3194,
    "general_boundary_nonzeros": 590, "general_boundary_zeros": 51, "high_theorem": 8,
    "negative_delta": 3040, "normalized_terms": 67632, "positive_delta": 528,
    "power_boundary_nonzeros": 0, "power_boundary_zeros": 63,
}
WITNESS_COVERAGE = 25
SOURCE_COVERAGE = 12
TAMPER_COVERAGE = 14
CRASH_COVERAGE = 8
PATH_COVERAGE = 40
MANIFEST_COVERAGE = 6
AST_COVERAGE = 16

ALLOWED_MODULES = {
    "argparse", "ast", "fractions", "hashlib", "json", "math", "os",
    "pathlib", "re", "stat", "subprocess", "sys", "tempfile",
}
EXACT_MATH = {"isqrt", "gcd", "lcm", "comb", "perm", "factorial"}
FORBIDDEN_NAMES = {
    "float", "complex", "eval", "exec", "compile", "getattr", "setattr", "__import__",
    "importlib", "builtins", "vars", "globals", "locals", "__float__", "numpy", "scipy",
    "sympy", "decimal", "statistics", "delattr", "breakpoint", "modules",
}


class GuardError(Exception):
    pass


class BundleError(Exception):
    pass


def guard(condition, reason):
    if not condition:
        raise GuardError(reason)


def audited_path(raw, allow_symlinks=False):
    unresolved = Path(raw)
    if not unresolved.is_absolute():
        unresolved = Path.cwd().joinpath(unresolved)
    path = Path(unresolved.anchor)
    try:
        for component in ("", *unresolved.parts[1:]):
            path = path.joinpath(component)
            status = os.lstat(path)
            guard(allow_symlinks or not stat.S_ISLNK(status.st_mode), "symlink")
        return unresolved.resolve(strict=True)
    except (OSError, RuntimeError):
        raise GuardError("path-component") from None


def temporary_parent(root):
    selected = None
    for name in ("TMPDIR", "TEMP", "TMP"):
        if name not in os.environ:
            continue
        raw = Path.cwd().joinpath(os.environ[name])
        lexical = Path(os.path.normpath(raw))
        guard(not raw.is_relative_to(root) and not lexical.is_relative_to(root), "temp-contained")
        target = audited_path(raw, allow_symlinks=True)
        guard(not target.is_relative_to(root), "temp-contained")
        guard(target.is_dir(), "temp-directory")
        if selected is None:
            selected = target
    if selected is not None:
        return selected
    for raw in ("/dev/shm", "/tmp", "/var/tmp"):
        if Path(raw).is_dir():
            target = audited_path(raw, allow_symlinks=True)
            if not Path(raw).is_relative_to(root) and not target.is_relative_to(root):
                return target
    raise GuardError("temp-directory")


def inventory(root, writing):
    entries = {entry.name: entry for entry in root.iterdir()}
    for entry in entries.values():
        guard(not stat.S_ISLNK(os.lstat(entry).st_mode), "symlink")
    required = set(AUTHORED) if writing else PUBLIC_FILES
    guard(required <= entries.keys() <= PUBLIC_FILES, "inventory")
    for entry in entries.values():
        guard(stat.S_ISREG(os.lstat(audited_path(entry)).st_mode), "file-type")
    return entries


def sha256(blob):
    return hashlib.sha256(blob).hexdigest()


def manifest_bytes(payloads):
    return "".join(f"{sha256(payloads[name])}  {name}\n" for name in sorted(COVERED)).encode("ascii")


def verify_manifest(root):
    with root.joinpath(MANIFEST).open("rb") as stream:
        raw = stream.read()
    guard(b"\r" not in raw, "manifest-crlf")
    lines = raw.split(b"\n")
    guard(lines[-1] == b"", "manifest-lines")
    seen = {}
    for line in lines[:-1]:
        match = re.fullmatch(rb"([0-9a-f]{64})  ([A-Za-z0-9_.-]+)", line)
        guard(match is not None, "manifest-lines")
        digest, name = (part.decode("ascii") for part in match.groups())
        guard(name not in seen, "manifest-duplicate")
        seen[name] = digest
    guard(seen.keys() == COVERED, "manifest-coverage")
    for name, digest in seen.items():
        guard(sha256(root.joinpath(name).read_bytes()) == digest, "manifest-digest")
    return len(seen)


def safe_identifier(name):
    return (name.casefold() not in FORBIDDEN_NAMES
            and (not name.startswith("__") or name in ("__name__", "__file__", "__doc__")))


def scan_source(source):
    try:
        tree = ast.parse(source)
    except (SyntaxError, ValueError):
        raise GuardError("ast-syntax") from None
    nodes = list(ast.walk(tree))
    math_modules = {"math"}
    for node in nodes:
        if isinstance(node, ast.ImportFrom):
            guard(not node.level and node.module in ALLOWED_MODULES, "ast-import")
            if node.module == "math":
                guard(all(item.name in EXACT_MATH for item in node.names), "ast-math")
        if isinstance(node, ast.Import):
            for item in node.names:
                guard(item.name in ALLOWED_MODULES, "ast-import")
                if item.name == "math":
                    math_modules.add(item.asname or item.name)
        if isinstance(node, ast.alias):
            guard(node.name != "*" and safe_identifier(node.name)
                  and (node.asname is None or safe_identifier(node.asname)), "ast-name")

    math_receivers = set()
    for node in nodes:
        if isinstance(node, ast.Attribute):
            guard(safe_identifier(node.attr), "ast-name")
            if isinstance(node.value, ast.Name) and node.value.id in math_modules:
                guard(node.attr in EXACT_MATH, "ast-math")
                math_receivers.add(node.value)
        if isinstance(node, ast.Constant):
            guard(type(node.value).__name__ not in ("float", "complex"), "ast-literal")
        guard(not isinstance(node, (ast.Div, ast.Assert)), "ast-operation")

    for node in nodes:
        if isinstance(node, ast.Name):
            guard(safe_identifier(node.id), "ast-name")
            if node.id in math_modules:
                guard(node in math_receivers and isinstance(node.ctx, ast.Load), "ast-math")
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            guard(safe_identifier(node.name), "ast-name")
        if isinstance(node, ast.arg):
            guard(safe_identifier(node.arg), "ast-name")
        if isinstance(node, (ast.Global, ast.Nonlocal)):
            guard(all(safe_identifier(name) for name in node.names), "ast-name")


def public_text(payload):
    prefixes = ("AS" "TRA", "SOL" "-", "OP" "US", "LP" "I", "SO" "P", "AU" "DIT",
                "Track" " S", "EXP" "-Q", "R" "4", "CS" "-", "KG" "-")
    guard(not any(word.encode() in payload for word in prefixes), "private-text")
    guard(not re.search(rb"\bP[012]\b", payload), "private-text")
    guard(b"/" b"home/" not in payload, "private-text")
    guard(not any(chr(code).encode() in payload for code in (0x2013, 0x2014)), "dash-text")


def printable_json(data):
    return (json.dumps(data, sort_keys=True, indent=2) + "\n").encode("ascii")


def command(script, root, *options, environment=None):
    return subprocess.run(
        [sys.executable, "-I", "-B", "-W", "error", str(script), "--root", str(root), *options],
        capture_output=True, timeout=17, check=False, env=environment,
    )


def checked_json(result, name):
    if result.returncode or result.stderr:
        details = result.stderr.decode("utf-8", errors="replace").strip()
        raise BundleError(f"{name} exited {result.returncode}: {details}")
    return json.loads(result.stdout)


def require_rejection(result, reason, label):
    expected = f"guard-reject:{reason}\n".encode("ascii")
    if result.returncode != 12 or result.stdout or result.stderr != expected:
        raise BundleError(f"{label} did not produce {expected.decode().strip()}")


def probe_environment():
    return {name: value for name, value in os.environ.items()
            if name not in ("TMPDIR", "TEMP", "TMP")}


def guard_controls(root, scratch, payloads):
    fixture = scratch.joinpath("fixture")
    fixture.mkdir()
    files = payloads | {RECEIPT: b"{}\n"}
    original_manifest = manifest_bytes(files)
    digest_file = fixture.joinpath(MANIFEST)
    for name, payload in files.items():
        fixture.joinpath(name).write_bytes(payload)
    digest_file.write_bytes(original_manifest)

    paths = {}
    manifests = {}
    exactness = {}
    env = probe_environment()

    def probe(engine, label, reason, target=fixture, environment=env, writing=False):
        options = ("--write" if writing else "--check",) if engine == CHECKER else ()
        result = command(root.joinpath(engine), target, *options, environment=environment)
        require_rejection(result, reason, f"{engine}/{label}")

    root_link = scratch.joinpath("root-link")
    root_link.symlink_to(fixture, target_is_directory=True)
    parent_link = scratch.joinpath("parent-link")
    parent_link.symlink_to(scratch, target_is_directory=True)
    safe_alias = scratch.joinpath("inside-alias")
    safe_alias.symlink_to(fixture, target_is_directory=True)
    outward = fixture.joinpath("outward")
    for engine in SOURCES:
        for case, requested in (("root-link", root_link),
                                ("parent-link", parent_link.joinpath(fixture.name)),
                                ("link-before-parent-traversal",
                                 parent_link.joinpath("..", scratch.name, fixture.name))):
            probe(engine, case, "symlink", target=requested)
            paths[f"{engine}/{case}"] = "symlink"
        for name in (CERTIFICATE, "README.md"):
            path = fixture.joinpath(name)
            backup = scratch.joinpath(name)
            path.rename(backup)
            path.symlink_to(backup)
            probe(engine, f"linked-{name}", "symlink")
            path.unlink()
            backup.rename(path)
            paths[f"{engine}/linked-{name}"] = "symlink"

        snapshot = {path.name: path.read_bytes() for path in fixture.iterdir()}
        for key in ("TMPDIR", "TEMP", "TMP"):
            probe(engine, key, "temp-contained",
                  environment=env | {key: str(fixture.joinpath("uncreated"))},
                  writing=engine == CHECKER)
            paths[f"{engine}/{key}"] = "temp-contained"
        probe(engine, "temp-resolves-inside", "temp-contained",
              environment=env | {"TMPDIR": str(safe_alias)})
        paths[f"{engine}/temp-resolves-inside"] = "temp-contained"
        outward.symlink_to(scratch, target_is_directory=True)
        probe(engine, "temp-spelled-inside", "temp-contained",
              environment=env | {"TMPDIR": str(outward)})
        paths[f"{engine}/temp-spelled-inside"] = "temp-contained"
        outward.unlink()
        if snapshot != {path.name: path.read_bytes() for path in fixture.iterdir()}:
            raise BundleError("temp guard changed fixture files")

    lines = original_manifest.splitlines(keepends=True)
    for label, reason, data in (
        ("crlf", "manifest-crlf", original_manifest.replace(b"\n", b"\r\n")),
        ("duplicate", "manifest-duplicate", original_manifest + lines[0]),
        ("omitted-entry", "manifest-coverage", b"".join(lines[1:])),
        ("extra-entry", "manifest-coverage", original_manifest + b"0"*64 + b"  Extra.txt\n"),
    ):
        digest_file.write_bytes(data)
        probe(CHECKER, label, reason)
        manifests[label] = reason
    digest_file.write_bytes(original_manifest)
    extra = fixture.joinpath("Extra.txt")
    extra.write_bytes(b"extra")
    probe(CHECKER, "extra-file", "inventory")
    extra.unlink()
    manifests["extra-file"] = "inventory"
    required = fixture.joinpath("README.md")
    required.unlink()
    probe(CHECKER, "missing-file", "inventory")
    required.write_bytes(files["README.md"])
    manifests["missing-file"] = "inventory"

    ast_cases = (
        (PRIMARY, "fractional-literal", "ast-literal", "unwanted = 1.25"),
        (ORACLE, "complex-literal", "ast-literal", "unwanted = 1j"),
        (MUTATOR, "eval", "ast-name", "eval('1')"),
        (CHECKER, "aliased-math", "ast-math", "import math as m\nm.sqrt(4)"),
        (ORACLE, "getattr", "ast-name", "getattr(object, 'anything')"),
        (PRIMARY, "math-from-alias", "ast-math", "from math import sqrt as exact"),
        (MUTATOR, "reflective-import", "ast-import", "import importlib as loader"),
        (ORACLE, "module-escape", "ast-math", "import math as m\nother = m"),
        (CHECKER, "star-import", "ast-math", "from math import *"),
        (MUTATOR, "reflection-namespace", "ast-name", "os.__dict__"),
        (PRIMARY, "float-name", "ast-name", "Float(1)"),
        (ORACLE, "inexact-module", "ast-import", "import decimal as number"),
        (CHECKER, "true-division", "ast-operation", "1 / 2"),
        (PRIMARY, "optimized-assert", "ast-operation", "assert False"),
        (MUTATOR, "dynamic-import", "ast-name", "__import__('os')"),
        (ORACLE, "reflective-call", "ast-name", "builtins.compile('', '', '')"),
    )
    for engine, label, reason, code in ast_cases:
        altered = files[engine] + b"\n" + code.encode("ascii") + b"\n"
        path = fixture.joinpath(engine)
        path.write_bytes(altered)
        digest_file.write_bytes(manifest_bytes(files | {engine: altered}))
        probe(CHECKER, label, reason)
        path.write_bytes(files[engine])
        exactness[label] = reason
    return {"paths": paths, "manifest": manifests, "ast": exactness}


def coverage(mathematics, mutations, guards, manifest_count):
    counts = mathematics["counts"]
    if counts != MATH_COVERAGE or len(mathematics["witnesses"]) != WITNESS_COVERAGE:
        raise BundleError("mathematical coverage")
    metrics = {"source_mutations": SOURCE_COVERAGE, "certificate_tampers": TAMPER_COVERAGE,
               "crash_controls": CRASH_COVERAGE}
    for key, per_engine in metrics.items():
        if (mutations[key].keys() != {PRIMARY, ORACLE}
                or any(len(rows) != per_engine for rows in mutations[key].values())):
            raise BundleError(f"{key} coverage")
    if mutations["crash_as_kill"] != 0:
        raise BundleError("crash classification failure")
    for key, count in (("paths", PATH_COVERAGE), ("manifest", MANIFEST_COVERAGE),
                       ("ast", AST_COVERAGE)):
        if len(guards[key]) != count:
            raise BundleError(f"{key} coverage")
    if manifest_count != 8:
        raise BundleError("manifest coverage")


def summary(mathematics, mutations, guards):
    counts = mathematics["counts"]
    totals = {name: sum(len(rows) for rows in mutations[name].values())
              for name in ("source_mutations", "certificate_tampers", "crash_controls")}
    theorem = counts["negative_delta"] + counts["positive_delta"]
    guard_count = sum(len(cases) for cases in guards.values())
    return (
        f"PASS exact theorem {theorem} box + {counts['high_theorem']} high; counterexamples=0\n"
        f"PASS box {counts['box_triples']} coefficients; {counts['box_zeros']} excluded zeros; "
        f"{counts['normalized_terms']} normalized terms in box\n"
        f"PASS witnesses {len(mathematics['witnesses'])}; engines 2\n"
        f"PASS source mutants {totals['source_mutations']}; "
        f"certificate rejections {totals['certificate_tampers']}; "
        f"crash controls {totals['crash_controls']}; crash_as_kill={mutations['crash_as_kill']}\n"
        f"PASS guards {guard_count}; SHA-256 8/8; PYCACHE=0\n"
    ).encode("ascii")


def write_generated(path, data):
    options = os.O_WRONLY | os.O_CREAT | os.O_TRUNC | os.O_NOFOLLOW
    with os.fdopen(os.open(path, options, 0o644), "wb") as stream:
        stream.write(data)


def verify(root, temp_parent, writing):
    entries = inventory(root, writing)
    manifest_count = len(COVERED) if writing else verify_manifest(root)
    for path in entries.values():
        public_text(path.read_bytes())
    for name in SOURCES:
        scan_source(root.joinpath(name).read_bytes())
    if not writing:
        prior = json.loads(root.joinpath(RECEIPT).read_bytes())
        if not isinstance(prior, dict) or prior.get("format") != 1:
            raise BundleError("receipt format")

    options = ("--pure-math",) if writing else ()
    primary = checked_json(command(root.joinpath(PRIMARY), root, *options), PRIMARY)
    oracle = checked_json(command(root.joinpath(ORACLE), root, *options), ORACLE)
    if printable_json(primary) != printable_json(oracle):
        raise BundleError("engines disagree")
    certificate = printable_json(primary)
    if not writing and root.joinpath(CERTIFICATE).read_bytes() != certificate:
        raise BundleError("certificate bytes differ from live mathematics")

    payloads = {name: root.joinpath(name).read_bytes() for name in AUTHORED}
    payloads[CERTIFICATE] = certificate
    with tempfile.TemporaryDirectory(prefix="krawtchouk-bundle-", dir=temp_parent) as temp:
        scratch = Path(temp)
        working = root
        if writing:
            working = scratch.joinpath("working")
            working.mkdir()
            for name in (*SOURCES, CERTIFICATE):
                working.joinpath(name).write_bytes(payloads[name])
        mutations = checked_json(command(root.joinpath(MUTATOR), working), MUTATOR)
        guards = guard_controls(root, scratch, payloads)

    coverage(primary, mutations, guards, manifest_count)
    stdout = summary(primary, mutations, guards)
    receipt = {"format": 1, "counts": primary["counts"], "witnesses": len(primary["witnesses"]),
               "mutations": mutations, "guards": guards, "manifest_entries": manifest_count,
               "check_stdout_sha256": sha256(stdout)}
    payloads[RECEIPT] = printable_json(receipt)
    if writing:
        for name, data in ((CERTIFICATE, certificate), (RECEIPT, payloads[RECEIPT]),
                           (MANIFEST, manifest_bytes(payloads))):
            write_generated(root.joinpath(name), data)
        verify_manifest(root)
    elif root.joinpath(RECEIPT).read_bytes() != payloads[RECEIPT]:
        raise BundleError("receipt differs from live verification")
    inventory(root, writing=False)
    sys.stdout.buffer.write(stdout)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    cli.add_argument("--root", default=str(Path(__file__).parent))
    args = cli.parse_args()
    try:
        audited_path(__file__)
        root = audited_path(args.root)
        guard(root.is_dir(), "root-directory")
        temp_parent = temporary_parent(root)
        verify(root, temp_parent, args.write)
    except GuardError as error:
        print(f"guard-reject:{error}", file=sys.stderr)
        return 12
    except (BundleError, OSError, ValueError, subprocess.TimeoutExpired) as error:
        print(f"bundle-reject:{error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
