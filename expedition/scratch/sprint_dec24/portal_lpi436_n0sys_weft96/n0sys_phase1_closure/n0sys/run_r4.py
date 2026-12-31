"""n0sys Phase 0 R4 parity harness, AST linter and receipt generator/checker.

Runs n0sys/verify_phase0.py and n0sys/mutate_phase0.py in all three isolated
modes ("-I -B", "-I -O -B", "-I -B -W error") and requires:
  * exit code 0 and empty stderr for every run,
  * byte-identical stdout across the three modes per tool,
  * identical JSON receipts (last stdout line) across modes,
  * strict-CLI probes ("--bogus", "-h --bogus") exiting 2 with a clean
    stderr message and no traceback for every CLI,
  * zero __pycache__ directories under n0sys/ and fixtures/ after the runs,
  * an AST lint over ALL .py files under n0sys/ and fixtures/ enforcing
    zero float literals/calls, zero complex literals/calls, zero bare
    assert statements, zero "/" true-division, and — in the runtime library
    modules (n0sys/{schema,graph,adjudicate,verge_adapter,runner}.py and
    fixtures/*.py) — zero eval/exec/subprocess.

Modes:
  --write   run all gates, then write R4_PHASE0_RECEIPT.json and SHA256SUMS_PHASE0.txt
            (relative paths only, deliverable set per the lead's scope
            ruling: n0sys/*.py, fixtures/*, docs/*.md,
            INTERFACE_CONTRACT.md, README.md).
  default / --check
            read-only verification: re-verify SHA256SUMS_PHASE0.txt against disk,
            verify R4_PHASE0_RECEIPT.json internal consistency, and re-run all
            gates comparing fresh results against the recorded receipt.
            Writes nothing.

Strict CLI: unknown, duplicate, mixed or mutually exclusive flags exit
with code 2 and a clean stderr message (no traceback).

Output: deterministic progress lines plus a final canonical-JSON receipt
line. Exit 0 only when every gate passes; 1 on any failure; 2 on CLI
errors. Pure Python standard library only.
"""

import argparse
import ast
import hashlib
import json
import os
import subprocess
import sys

TOOL = "run_r4"
MY_SCHEMA_VERSION = "0.1.0"

USAGE = (
    "usage: run_r4 [-h] [--help] [--write | --check]\n"
    "R4 parity harness, AST linter and receipt generator/checker\n"
)

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

MODES = (
    ("-I", "-B"),
    ("-I", "-O", "-B"),
    ("-I", "-B", "-W", "error"),
)
MODE_NAMES = ("-I -B", "-I -O -B", "-I -B -W error")
TOOLS = ("verify_phase0.py", "mutate_phase0.py")
ALL_CLIS = ("verify_phase0.py", "mutate_phase0.py", "run_r4.py")
CLI_PROBES = (("--bogus",), ("-h", "--bogus"))

RUNTIME_MODULES = (
    "n0sys/schema.py",
    "n0sys/graph.py",
    "n0sys/state.py",
    "n0sys/controls.py",
    "n0sys/adjudicate.py",
    "n0sys/verge_adapter.py",
    "n0sys/runner.py",
)
LINT_DIRS = ("n0sys", "fixtures")
RECEIPT_NAME = "R4_PHASE0_RECEIPT.json"
SUMS_NAME = "SHA256SUMS_PHASE0.txt"

# Home-path leak marker, constructed so the literal never appears in source.
HOME_MARKER = os.sep + "home" + os.sep


class CLIError(Exception):
    """Strict command-line usage error (maps to exit code 2)."""


_FLAG_ALIASES = {
    "-h": "help",
    "--help": "help",
    "--write": "write",
    "--check": "check",
}


def parse_argv(argv):
    """Strict argument parsing: unknown/duplicate/mixed/exclusive flags."""
    seen = set()
    for token in argv:
        if token not in _FLAG_ALIASES:
            raise CLIError("unrecognized argument: " + str(token))
        canon = _FLAG_ALIASES[token]
        if canon in seen:
            raise CLIError("duplicate argument: " + str(token))
        seen.add(canon)
    if "write" in seen and "check" in seen:
        raise CLIError("--write and --check are mutually exclusive")
    parser = argparse.ArgumentParser(prog="run_r4", add_help=False)
    parser.add_argument("-h", "--help", action="store_true", dest="help")
    parser.add_argument("--write", action="store_true", dest="write")
    parser.add_argument("--check", action="store_true", dest="check")
    return parser.parse_args(argv)


def _canonical_json(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def _sha256_hex(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def _sha256_file(path):
    with open(path, "rb") as handle:
        return _sha256_bytes(handle.read())


def _deliverable_files():
    """Deliverable set for SHA256SUMS_PHASE0.txt (lead scope ruling, seq-32)."""
    files = []
    for name in sorted(os.listdir(os.path.join(ROOT, "n0sys"))):
        if name.endswith(".py"):
            files.append("n0sys/" + name)
    for name in sorted(os.listdir(os.path.join(ROOT, "fixtures"))):
        if name.endswith(".py") or name.endswith(".json"):
            files.append("fixtures/" + name)
    docs_dir = os.path.join(ROOT, "docs")
    if os.path.isdir(docs_dir):
        for name in sorted(os.listdir(docs_dir)):
            if name.endswith(".md"):
                files.append("docs/" + name)
    files.append("INTERFACE_CONTRACT.md")
    files.append("README.md")
    return sorted(files)


def _run_tool(tool, mode_flags, extra_argv=()):
    """Run one CLI in one isolated mode; return (exit, stdout, stderr)."""
    cmd = (
        [sys.executable]
        + list(mode_flags)
        + [os.path.join("n0sys", tool)]
        + list(extra_argv)
    )
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    proc = subprocess.run(
        cmd, cwd=ROOT, env=env, capture_output=True, text=True, timeout=900
    )
    return proc.returncode, proc.stdout, proc.stderr


def _lint_python_files():
    """AST lint over all .py under n0sys/ and fixtures/."""
    files = []
    for directory in LINT_DIRS:
        for name in sorted(os.listdir(os.path.join(ROOT, directory))):
            if name.endswith(".py"):
                files.append(directory + "/" + name)
    runtime = set(RUNTIME_MODULES)
    for rel in files:
        if rel.startswith("fixtures/"):
            runtime.add(rel)
    violations = []

    def flag(rel, line, rule):
        violations.append({"file": rel, "line": line, "rule": rule})

    for rel in files:
        path = os.path.join(ROOT, rel)
        with open(path, "r", encoding="utf-8") as handle:
            text = handle.read()
        if HOME_MARKER in text:
            flag(rel, 0, "home_path")
        tree = ast.parse(text, filename=rel)
        is_runtime = rel in runtime
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant):
                if type(node.value) is float:
                    flag(rel, node.lineno, "float_literal")
                elif type(node.value) is complex:
                    flag(rel, node.lineno, "complex_literal")
            elif isinstance(node, ast.Assert):
                flag(rel, node.lineno, "bare_assert")
            elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
                flag(rel, node.lineno, "true_division")
            elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
                flag(rel, node.lineno, "true_division")
            elif isinstance(node, ast.Call):
                func = node.func
                if isinstance(func, ast.Name):
                    if func.id == "float":
                        flag(rel, node.lineno, "float_call")
                    elif func.id == "complex":
                        flag(rel, node.lineno, "complex_call")
                    elif is_runtime and func.id in ("eval", "exec"):
                        flag(rel, node.lineno, "eval_exec")
            elif isinstance(node, ast.Import):
                if is_runtime:
                    for alias in node.names:
                        if alias.name == "subprocess" or alias.name.startswith(
                            "subprocess."
                        ):
                            flag(rel, node.lineno, "subprocess_import")
            elif isinstance(node, ast.ImportFrom):
                if is_runtime and (node.module or "") == "subprocess":
                    flag(rel, node.lineno, "subprocess_import")
            elif isinstance(node, ast.Name):
                if is_runtime and node.id == "subprocess":
                    flag(rel, node.lineno, "subprocess_use")
    violations.sort(key=lambda v: (v["file"], v["line"], v["rule"]))
    return files, violations


def _find_pycache():
    found = []
    for directory in LINT_DIRS:
        for dirpath, dirnames, _filenames in os.walk(os.path.join(ROOT, directory)):
            for dirname in dirnames:
                if dirname == "__pycache__":
                    found.append(
                        os.path.relpath(os.path.join(dirpath, dirname), ROOT)
                    )
    return sorted(found)


def _run_gates():
    """Run every R4 gate; return a pure-JSON report dict."""
    report = {"tools": {}, "cli_strict": {}, "lint": {}, "pycache": {}}
    for tool in TOOLS:
        entry = {"modes": [], "stdout_hashes": [], "receipt_hashes": []}
        stdouts = []
        for flags, name in zip(MODES, MODE_NAMES):
            code, out, err = _run_tool(tool, flags)
            lines = out.strip().splitlines()
            receipt = None
            if lines:
                try:
                    receipt = json.loads(lines[-1])
                except ValueError:
                    receipt = None
            entry["modes"].append({
                "mode": name,
                "exit": code,
                "stderr_empty": err == "",
                "stdout_sha256": _sha256_hex(out),
            })
            entry["stdout_hashes"].append(_sha256_hex(out))
            entry["receipt_hashes"].append(
                (receipt or {}).get("receipt_hash")
            )
            stdouts.append(out)
            print(
                "MODE "
                + name
                + " "
                + tool
                + " exit="
                + str(code)
                + " stderr_empty="
                + ("true" if err == "" else "false")
                + " stdout_sha256="
                + _sha256_hex(out)
            )
        entry["byte_identical"] = (
            len(set(stdouts)) == 1
            and all(m["exit"] == 0 for m in entry["modes"])
            and all(m["stderr_empty"] for m in entry["modes"])
        )
        entry["receipt_consistent"] = (
            len(set(entry["receipt_hashes"])) == 1
            and entry["receipt_hashes"][0] is not None
        )
        report["tools"][tool] = entry
        print(
            "PARITY "
            + tool
            + " byte_identical="
            + ("true" if entry["byte_identical"] else "false")
            + " receipt_consistent="
            + ("true" if entry["receipt_consistent"] else "false")
        )
    for tool in ALL_CLIS:
        for probe in CLI_PROBES:
            code, out, err = _run_tool(tool, ("-I", "-B"), probe)
            ok = code == 2 and err != "" and "Traceback" not in err and out == ""
            key = tool + " " + " ".join(probe)
            report["cli_strict"][key] = ok
            print(
                "CLISTRICT "
                + key
                + " exit="
                + str(code)
                + " ok="
                + ("true" if ok else "false")
            )
    pycache = _find_pycache()
    report["pycache"] = {"free": len(pycache) == 0, "dirs": pycache}
    print("PYCACHE free=" + ("true" if not pycache else "false"))
    files, violations = _lint_python_files()
    report["lint"] = {
        "files_scanned": len(files),
        "files": files,
        "violations": violations,
    }
    print(
        "LINT files="
        + str(len(files))
        + " violations="
        + str(len(violations))
    )
    for violation in violations:
        print(
            "LINTVIOLATION "
            + violation["file"]
            + ":"
            + str(violation["line"])
            + " "
            + violation["rule"]
        )
    gates_ok = (
        all(
            entry["byte_identical"] and entry["receipt_consistent"]
            for entry in report["tools"].values()
        )
        and all(report["cli_strict"].values())
        and report["pycache"]["free"]
        and len(violations) == 0
    )
    report["gates_ok"] = gates_ok
    print("GATES ok=" + ("true" if gates_ok else "false"))
    return report


def _build_receipt(report, sums_text, sums_files):
    receipt = {
        "tool": TOOL,
        "schema_version": MY_SCHEMA_VERSION,
        "modes": list(MODE_NAMES),
        "tools": report["tools"],
        "cli_strict": report["cli_strict"],
        "pycache_free": report["pycache"]["free"],
        "lint": {
            "files_scanned": report["lint"]["files_scanned"],
            "violations": report["lint"]["violations"],
        },
        "gates_ok": report["gates_ok"],
        "sums_sha256": _sha256_hex(sums_text),
        "sums_files": sums_files,
    }
    receipt["receipt_hash"] = _sha256_hex(_canonical_json(receipt))
    return receipt


def _sums_text():
    lines = []
    for rel in _deliverable_files():
        lines.append(_sha256_file(os.path.join(ROOT, rel)) + "  " + rel)
    return "\n".join(lines) + "\n", len(lines)


def _write_mode():
    report = _run_gates()
    if not report["gates_ok"]:
        print("WRITE aborted: gates do not pass")
        receipt = {
            "tool": TOOL,
            "schema_version": MY_SCHEMA_VERSION,
            "mode": "write",
            "gates_ok": False,
            "ok": False,
        }
        receipt["receipt_hash"] = _sha256_hex(_canonical_json(receipt))
        print(_canonical_json(receipt))
        return 1
    sums_text, sums_files = _sums_text()
    receipt = _build_receipt(report, sums_text, sums_files)
    receipt_path = os.path.join(ROOT, RECEIPT_NAME)
    sums_path = os.path.join(ROOT, SUMS_NAME)
    with open(receipt_path, "w", encoding="utf-8") as handle:
        handle.write(_canonical_json(receipt) + "\n")
    with open(sums_path, "w", encoding="utf-8") as handle:
        handle.write(sums_text)
    print("WROTE " + RECEIPT_NAME + " sha256=" + _sha256_file(receipt_path))
    print("WROTE " + SUMS_NAME + " sha256=" + _sha256_file(sums_path))
    out_receipt = {
        "tool": TOOL,
        "schema_version": MY_SCHEMA_VERSION,
        "mode": "write",
        "gates_ok": True,
        "receipt_hash": receipt["receipt_hash"],
        "sums_sha256": receipt["sums_sha256"],
        "sums_files": sums_files,
        "ok": True,
    }
    out_receipt["receipt_hash"] = _sha256_hex(
        _canonical_json(dict((k, v) for k, v in out_receipt.items() if k != "receipt_hash"))
    )
    print(_canonical_json(out_receipt))
    return 0


def _check_mode():
    problems = []
    sums_path = os.path.join(ROOT, SUMS_NAME)
    sums_text = ""
    if not os.path.exists(sums_path):
        problems.append(SUMS_NAME + " missing")
    else:
        with open(sums_path, "r", encoding="utf-8") as handle:
            sums_text = handle.read()
    entries = {}
    for line in sums_text.splitlines():
        if not line.strip():
            continue
        parts = line.split("  ", 1)
        if len(parts) != 2:
            problems.append("malformed sums line: " + repr(line))
            continue
        digest, rel = parts
        if os.path.isabs(rel) or ".." in rel.split("/"):
            problems.append("non-relative sums path: " + rel)
            continue
        entries[rel] = digest
    expected = set(_deliverable_files())
    if set(entries.keys()) != expected:
        problems.append(
            "sums file set mismatch missing="
            + repr(sorted(expected - set(entries.keys())))
            + " extra="
            + repr(sorted(set(entries.keys()) - expected))
        )
    for rel in sorted(entries.keys()):
        path = os.path.join(ROOT, rel)
        if not os.path.exists(path):
            problems.append("sums entry missing on disk: " + rel)
            continue
        if _sha256_file(path) != entries[rel]:
            problems.append("sums hash mismatch: " + rel)
    receipt = None
    receipt_path = os.path.join(ROOT, RECEIPT_NAME)
    if not os.path.exists(receipt_path):
        problems.append(RECEIPT_NAME + " missing")
    else:
        with open(receipt_path, "r", encoding="utf-8") as handle:
            try:
                receipt = json.loads(handle.read())
            except ValueError:
                problems.append(RECEIPT_NAME + " is not valid JSON")
                receipt = None
    if receipt is not None:
        body = dict((k, v) for k, v in receipt.items() if k != "receipt_hash")
        if receipt.get("receipt_hash") != _sha256_hex(_canonical_json(body)):
            problems.append("receipt_hash self-consistency mismatch")
        if receipt.get("gates_ok") is not True:
            problems.append("recorded gates_ok is not true")
        if receipt.get("sums_sha256") != _sha256_hex(sums_text):
            problems.append("recorded sums_sha256 does not match " + SUMS_NAME)
    print("CHECK sums_entries=" + str(len(entries)) + " problems_so_far=" + str(len(problems)))
    # Re-run every gate and compare against the recorded receipt.
    report = _run_gates()
    if receipt is not None:
        recorded_tools = receipt.get("tools") or {}
        for tool in TOOLS:
            recorded = recorded_tools.get(tool) or {}
            fresh = report["tools"].get(tool) or {}
            if recorded.get("modes") != fresh.get("modes"):
                problems.append("fresh modes differ from receipt: " + tool)
            if recorded.get("byte_identical") != fresh.get("byte_identical"):
                problems.append("fresh byte_identical differs: " + tool)
            if recorded.get("receipt_hashes") != fresh.get("receipt_hashes"):
                problems.append("fresh receipt hashes differ: " + tool)
        if (receipt.get("cli_strict") or {}) != report["cli_strict"]:
            problems.append("fresh cli_strict differs from receipt")
        if receipt.get("pycache_free") != report["pycache"]["free"]:
            problems.append("fresh pycache state differs from receipt")
        recorded_lint = receipt.get("lint") or {}
        if recorded_lint.get("violations") != report["lint"]["violations"]:
            problems.append("fresh lint violations differ from receipt")
        if recorded_lint.get("files_scanned") != report["lint"]["files_scanned"]:
            problems.append("fresh lint file count differs from receipt")
    if report["gates_ok"] is not True:
        problems.append("fresh gates do not pass")
    for problem in problems:
        print("PROBLEM " + problem)
    out_receipt = {
        "tool": TOOL,
        "schema_version": MY_SCHEMA_VERSION,
        "mode": "check",
        "problems": sorted(problems),
        "fresh_gates_ok": report["gates_ok"],
        "ok": len(problems) == 0,
    }
    out_receipt["receipt_hash"] = _sha256_hex(
        _canonical_json(dict((k, v) for k, v in out_receipt.items() if k != "receipt_hash"))
    )
    print("CHECK problems=" + str(len(problems)) + " ok=" + ("true" if not problems else "false"))
    print(_canonical_json(out_receipt))
    if problems:
        return 1
    return 0


def main(argv):
    try:
        args = parse_argv(argv)
    except CLIError as error:
        sys.stderr.write("run_r4: error: " + str(error) + "\n")
        return 2
    if args.help:
        sys.stdout.write(USAGE)
        return 0
    if args.write:
        return _write_mode()
    return _check_mode()


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
