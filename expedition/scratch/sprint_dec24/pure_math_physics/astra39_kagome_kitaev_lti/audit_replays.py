#!/usr/bin/env python3
"""Static checks and optional three-mode reproduction, Python >= 3.10."""
import argparse
import ast
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
RUNS = (
    ("verification", "verify_kagome_kitaev_lti.py"),
    ("torus_verification", "verify_kagome_kitaev_lti.py", "--torus-check"),
    ("mutation_audit", "mutate_kagome_kitaev_lti.py"),
    ("tile_lines", "check_periodic_tiles.py"),
    ("comparisons", "compare_bounds.py"),
)
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))


def inspect_file(filename):
    tree = ast.parse(ROOT.joinpath(filename).read_bytes(), filename)
    nodes = list(ast.walk(tree))
    floats = sum(isinstance(node, ast.Constant) and type(node.value) in (float, complex)
                 for node in nodes)
    divides = sum(isinstance(node, ast.Div) for node in nodes)
    checks = sum(isinstance(node, ast.Assert) for node in nodes)
    imports = set()
    for node in nodes:
        if isinstance(node, ast.Import):
            imports.update(alias.name.split(".")[0] for alias in node.names)
        if isinstance(node, ast.ImportFrom):
            if node.level or not node.module:
                raise ValueError("relative import")
            imports.add(node.module.split(".")[0])
    if floats or divides or checks or imports - sys.stdlib_module_names:
        raise ValueError("audit failed for "+filename)
    print(f"PASS {filename} floats={floats} true_div={divides} assert={checks} imports=stdlib")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    for name in sorted({item[1] for item in RUNS} | {Path(__file__).name}):
        inspect_file(name)
    if args.replay:
        for stem, *program in RUNS:
            ref = ROOT.joinpath(stem+".txt").read_bytes()
            for mode in MODES:
                result = subprocess.run([sys.executable, *mode, *program], cwd=ROOT,
                                        capture_output=True, check=True)
                if result.stdout != ref or result.stderr:
                    raise ValueError("transcript mismatch "+stem+" "+repr(mode))
            print(f"PASS {stem}.txt 3x exit=0 stderr=0 SHA256={sha256(ref).hexdigest()}", flush=True)


if __name__ == "__main__":
    main()
