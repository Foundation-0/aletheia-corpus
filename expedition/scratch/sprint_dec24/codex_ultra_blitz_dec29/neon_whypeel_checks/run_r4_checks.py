#!/usr/bin/env python3
"""R4 3-mode parity & AST hygiene runner for neon_whypeel_checks."""

import ast
import hashlib
import os
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
SCRIPTS = [
    "check_01_positivity_symmetry_walls.py",
    "check_02_tensor_gauge_shtuka_laver.py",
    "check_03_coarse_entropy_nonabelian_eim1.py",
    "check_04_meta02_hook_holonomy_lock.py",
]
MODES = [
    ("I_B", [sys.executable, "-I", "-B"]),
    ("I_O_B", [sys.executable, "-I", "-O", "-B"]),
    ("I_B_Werror", [sys.executable, "-I", "-B", "-W", "error"]),
]


def ast_audit(path: pathlib.Path) -> None:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise ValueError(f"Bare assert in {path.name}:{node.lineno}")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise ValueError(f"Float literal {node.value!r} in {path.name}:{node.lineno}")
        if isinstance(node, ast.Name) and node.id == "float":
            raise ValueError(f"float() reference in {path.name}:{node.lineno}")


def main() -> int:
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["CUDA_VISIBLE_DEVICES"] = ""
    env["OMP_NUM_THREADS"] = "1"

    receipt_lines = ["NEON_WHYPEEL_CHECKS R4 RECEIPT", "=============================="]
    for name in SCRIPTS:
        p = HERE / name
        ast_audit(p)
        outputs = {}
        for mode_label, prefix in MODES:
            proc = subprocess.run(
                prefix + [str(p)],
                capture_output=True,
                text=True,
                env=env,
                check=False,
            )
            if proc.returncode != 0:
                raise RuntimeError(f"{name} failed in {mode_label} (rc={proc.returncode}):\n{proc.stderr}\n{proc.stdout}")
            if proc.stderr != "":
                raise RuntimeError(f"{name} non-empty stderr in {mode_label}:\n{proc.stderr}")
            outputs[mode_label] = proc.stdout

        ref = outputs["I_B"]
        for mode_label, out in outputs.items():
            if out != ref:
                raise RuntimeError(f"R4 output drift in {name} mode {mode_label}")
        sha_out = hashlib.sha256(ref.encode("utf-8")).hexdigest()
        receipt_lines.append(f"\n--- {name} | AST=CLEAN (0 floats, 0 asserts) | R4=3/3 BYTE-IDENTICAL | stdout_sha256={sha_out} ---")
        receipt_lines.append(ref.rstrip("\n"))

    receipt_text = "\n".join(receipt_lines) + "\n"
    (HERE / "R4_RECEIPT.txt").write_text(receipt_text, encoding="utf-8")

    # Write SHA256SUMS for all scripts + receipt
    sum_lines = []
    for fname in SCRIPTS + ["run_r4_checks.py", "R4_RECEIPT.txt"]:
        digest = hashlib.sha256((HERE / fname).read_bytes()).hexdigest()
        sum_lines.append(f"{digest}  {fname}")
    (HERE / "SHA256SUMS").write_text("\n".join(sum_lines) + "\n", encoding="utf-8")

    print(receipt_text, end="")
    return 0


if __name__ == "__main__":
    sys.exit(main())
