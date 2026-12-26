#!/usr/bin/env python3
"""Verify the archive and rerun all three checks with Python 3.10+."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def run(program, *args):
    return subprocess.check_output(
        [sys.executable, "-I", "-B", "-X", "utf8", program, *args],
        cwd=ROOT, encoding="utf-8"
    )


def main():
    for line in (ROOT / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        expected, name = line.split("  ", 1)
        if Path(name).name != name or sha256((ROOT / name).read_bytes()).hexdigest() != expected:
            raise ValueError(f"Checksum failed for {name}")
    print("All archived checksums match.")

    table = (ROOT / "coordinates.tex").read_text(encoding="utf-8")
    rows = re.findall(r"\\rid\{(\d+)(?:--(\d+))?\}&([012]{36})", table)
    if len(rows) != 107:
        raise ValueError("Unexpected number of strings in the table")
    for pos, label in enumerate("AB"):
        obj = json.loads((ROOT / (label + ".json")).read_text(encoding="utf-8"))
        if obj != json.loads(run("Davenport_Rang31.py", "--json", "--zeuge", label)):
            raise ValueError(f"JSON disagrees with original program for {label}")
        printed = {}
        for start, end, digits in rows[pos:94:2] + rows[94:]:
            for i in range(int(start), int(end or start) + 1):
                if i in printed:
                    raise ValueError(f"Repeated index {i} for {label}")
                printed[i] = digits
        expected = {i: "".join(map(str, v)) + str(h) for i, (v, h) in
                    enumerate(zip(obj["coordinates"], obj["height"], strict=True), 1)}
        if printed != expected:
            raise ValueError(f"Table disagrees with JSON for {label}")
        print(f"{label} matches the original program and note source.")

    for program, log in [("independent31.py", "independent-check.txt"),
                         ("Davenport_Rang31.py", "original-check.txt")]:
        result = run(program)
        print(result, end="")
        if result != (ROOT / log).read_text(encoding="utf-8"):
            raise ValueError(f"Check the output against {log}")
    print("Both certificates passed all three checks.")


if __name__ == "__main__":
    main()
