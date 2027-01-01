"""Reproduce the release checks, including both executable proof blocks."""

import ast
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent
ORACLE = "verify_tri_operator_independent.py"
TARGETS = (
    "tri_operator_theory.py",
    "tri_operator_inference.py",
    "frsi_long_seq_operator.py",
    ORACLE,
    "check_tri_operator_differential.py",
    "refs/graph_det_layer.py",
    "SOP27_WHY_PEEL_TRI_OPERATOR.md",
    "TRI_OPERATOR_RELATIONAL_ADDENDUM.md",
)
DOCS = ("TRI_OPERATOR_RELATIONAL_SPEC.md", "TRI_OPERATOR_INDEPENDENT_AUDIT.md",
        "SWARM_TRI_OPERATOR_REPORT.md")
RECEIPT = "SWARM_TRI_OPERATOR_RECEIPT.md"
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return sha256(data).hexdigest()


def check_records():
    required = {*TARGETS, *DOCS, RECEIPT, Path(__file__).name}
    records = {}
    for line in (ROOT / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines():
        value, name = line.split("  ")
        require(name in required and name not in records, f"unexpected record {name}")
        require(digest((ROOT / name).read_bytes()) == value, f"source changed {name}")
        records[name] = value
    require(records.keys() == required, "incomplete manifest")
    lines = (ROOT / RECEIPT).read_text(encoding="utf-8").splitlines()
    require(len(lines) <= 15, "receipt exceeds 15 lines")
    expected = {}
    for name in (*TARGETS, *DOCS):
        rows = [line.split() for line in lines if line.startswith(records[name] + "  ")]
        require(len(rows) == 1 and rows[0][:2] == [records[name], name],
                f"missing or ambiguous receipt for {name}")
        if name in TARGETS:
            require(len(rows[0]) == 4 and rows[0][2] == "stdout", f"missing stdout {name}")
            expected[name] = rows[0][3]
    return expected


def source(name):
    code = (ROOT / name).read_bytes()
    if name.endswith(".md"):
        blocks = code.split(b"```python\n")
        require(len(blocks) == 2, f"expected one Python block in {name}")
        code, fence, _ = blocks[1].partition(b"\n```")
        require(fence, f"unterminated Python block in {name}")
        code += b"\n"
    for node in ast.walk(ast.parse(code, filename=name)):
        if isinstance(node, ast.Assert) or (
            isinstance(node, ast.Constant) and isinstance(node.value, (float, complex))
        ):
            raise RuntimeError(f"assertion or inexact literal in {name} at {node.lineno}")
    return code


def no_cache(directory):
    for pattern in ("__pycache__", "*.pyc"):
        require(next(directory.rglob(pattern), None) is None, f"{pattern} found")


def execute(directory, mode, name, code):
    block = name.endswith(".md")
    result = subprocess.run(
        [sys.executable, *mode, "-" if block else name], cwd=directory,
        input=code if block else b"", capture_output=True, check=False,
    )
    require(result.returncode == 0 and not result.stderr,
            f"{name} {mode} exited {result.returncode} with stderr {result.stderr!r}")
    no_cache(directory)
    return result.stdout


def verify():
    expected = check_records()
    no_cache(ROOT)
    source(Path(__file__).name)
    for name in TARGETS:
        code = source(name)
        outputs = [execute(ROOT, mode, name, code) for mode in MODES]
        if name == ORACLE:
            for mode in MODES:
                with TemporaryDirectory() as tmp:
                    isolated = Path(tmp)
                    (isolated / name).write_bytes(code)
                    outputs.append(execute(isolated, mode, name, code))
        require(len(set(outputs)) == 1, f"stdout differs for {name}")
        require(digest(outputs[0]) == expected[name], f"stdout digest mismatch for {name}")
        print(name, len(outputs), "runs", len(outputs[0]), "bytes", expected[name])
    check_records()
    print("PASS", (len(TARGETS) + 1) * len(MODES), "runs, stderr 0 B, PYCACHE=0")
    print("SYMBOLIC_ALGORITHMIC_REFERENCE NO_PROMOTION")


if __name__ == "__main__":
    verify()
