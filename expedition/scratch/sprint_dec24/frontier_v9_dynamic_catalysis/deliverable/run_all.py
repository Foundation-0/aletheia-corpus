#!/usr/bin/env python3
"""Build an isolated kernel, solve and verify, then compare or export the JSON files."""
import argparse
import ast
import hashlib
import json
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
BUILD = ["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-ffp-contract=off",
         "-fno-fast-math", "-fPIC", "-shared"]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out-dir", type=Path, help="export a new set of receipts instead of comparing the sealed files")
    args = ap.parse_args()
    for path in ROOT.glob("*.py"):
        if any(isinstance(node, ast.Assert) for node in ast.walk(ast.parse(path.read_bytes()))):
            raise RuntimeError("unexpected assertion in "+path.name)
    env = dict(os.environ, CUDA_VISIBLE_DEVICES="", PYTHONDONTWRITEBYTECODE="1",
               OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1", NUMEXPR_NUM_THREADS="1")
    py = [sys.executable, "-I"] + ["-O"]*sys.flags.optimize + ["-B"]
    if "error" in sys.warnoptions:
        py += ["-W", "error"]

    def run(cmd):
        proc = subprocess.run(cmd, env=env, cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True)
        return proc.stdout.strip()

    with tempfile.TemporaryDirectory(prefix="catalysis-") as folder:
        tmp = Path(folder)
        lib = tmp/"kernel.so"
        data, audit, receipt = [tmp/name for name in ("results.json", "audit_results.json", "receipt.json")]
        compiler = os.environ.get("CC", "cc")
        run([compiler, *BUILD, "catalysis_kernel.c", "-lm", "-o", lib])
        run([compiler, *BUILD[:-2], "kernel_checks.c", "-lm", "-o", tmp/"probe"])
        print(run([tmp/"probe"]), flush=True)
        solver = run([*py, "dynamic_catalysis_solver.py", "--lib", lib, "--out", data, "--workers", "3"])
        print(solver, flush=True)
        with ThreadPoolExecutor(max_workers=2) as pool:
            checks = [pool.submit(run, [*py, "independent_verifier.py", data]),
                      pool.submit(run, [*py, "audit_verifier.py", data, "--out", audit])]
            reports = [check.result() for check in checks]
        for line in reports:
            print(line)
        summary = dict(flags=BUILD, solver=solver, verifiers=reports,
                       sha256={f.name: digest(f) for f in (data, audit)})
        receipt.write_text(json.dumps(summary, indent=2, sort_keys=True)+"\n", encoding="utf-8")
        if args.out_dir:
            args.out_dir.mkdir(parents=True, exist_ok=True)
        for path in (data, audit, receipt):
            if args.out_dir:
                (args.out_dir/path.name).write_bytes(path.read_bytes())
            elif (ROOT/path.name).read_bytes() != path.read_bytes():
                raise RuntimeError(path.name+" differs from reference, use --out-dir to inspect local results")
            print(digest(path), path.name)


if __name__ == "__main__":
    main()
