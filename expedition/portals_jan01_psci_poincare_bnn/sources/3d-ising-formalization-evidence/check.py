#!/usr/bin/env python3
"""Verify the comparator inputs without a Lean build."""

from hashlib import sha256
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
# Identifiers of the combined run recorded in verification/comparator-linux-2026-12-20.md.
PINS = {
    "verification/SHA256SUMS": "c88420c319396697d1f391c57967d2ee6d7b453587b4161dee2cf03ffddf598d",
    "verification/run.py": "510756fc018e768e1a86105b7556e706254273b841fb3c00c7ff808f0c3fd01b",
    "3d-ising-lean/comparator.json": "7ee4cbd9da722b7c9740e9a974fdb63151a7211d931905d83885d9af3853b079",
}


def main():
    for name, digest in PINS.items():
        if sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            sys.exit(f"Snapshot mismatch: {name}")
    subprocess.run(
        [sys.executable, "-I", "verification/run.py", "--verify-only"], check=True, cwd=ROOT
    )


if __name__ == "__main__":
    try:
        main()
    except OSError as error:
        sys.exit(str(error))
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
