#!/usr/bin/env python3
"""Checks for the Mechanism A pack.

Pins the J = 1 predicates, the fraction gap, the leaf-table digest, and the
post-order peaks. If NS_REPO points at a checkout of the certificate
program, the patch is applied with patch -p1 --dry-run and the tree is left
unchanged. The default run does not need that variable.
"""

from __future__ import annotations

import ast
import hashlib
import os
import subprocess
import sys
from pathlib import Path

PACK = Path(__file__).resolve().parent
STREAM = PACK.parent / "ns_cert_stream"
sys.path.insert(0, str(PACK))

import mech_a_oracle as oracle
import tree_stack_planner as planner


LEAVES_SHA256 = "575894fa0013123a4936bc92d8e9178558fa1d05de0152a6f86fb97e64f6b15c"

PATCH_NEEDLES = (
    'require(J >= 1, "there is not at least one tail level")',
    '-    require(J == 1, "there is not exactly one tail level")',
    "forcing_level = levels[-1]",
    '-        require(abs(l) <= levels[0] and abs(l - n) <= levels[0], "no mode of a forcing field lies in a piece")',
    "if len(levels) == 1:",
    "one level: every cell resolves exactly the blocks |l| <= l_*",
    "def _strict_exterior(rho, z, radius=165):",
    "math.frexp",
    "strict_exterior = _strict_exterior(cc.box[:, 0], cc.box[:, 2])",
    "a cell that meets |y| <= 165 uses the highest zone",
    "enc.class_functions[(tail_class, mode_class)]",
    '-        require(bool(np.all(e_omega >= 0)) and bool(np.all(enc.class_functions[(1, 0)][1] >= enc.c)),',
    'weights["last_level"]',
    '-    require(isinstance(weights["first_tail_level"], int)',
    'count["lb"] <= weights["first_tail_level"]',
    '"l_b <= first_tail_level"',
    "a/certificate/nsorbit/weights/functions.py",
    "a/certificate/nsorbit/weights/tail.py",
    "a/certificate/nsorbit/plane/admissible_charge.py",
    "a/certificate/nsorbit/final.py",
)

PINS = {
    "balanced_port_heavy": 33,
    "balanced_port_light": 33,
    "balanced_strahler": 5,
    "data_files": 80670,
    "gap_exterior": "47/50",
    "h_norm_exterior_cells_floor_at_least_78": 363,
    "h_norm_exterior_cells_floor_below_78": 819,
    "j1_cases": 7726,
    "margin_166": "3533/344450",
    "naive_ports": 75799,
    "octree_depth": 4,
    "octree_k": 8,
    "octree_leaf_weight": 5,
    "port_file_percent": "93.96",
    "port_file_share": "75799/80670",
    "real_exterior_cells": 1182,
    "real_exterior_ports": 567,
    "real_interior_cells": 1334,
    "real_interior_ports": 75022,
    "real_max_cell_ports": 119,
    "real_nodes": 3397,
    "real_on_circle": 0,
    "real_pebble_heavy": 12,
    "real_port_geom": 130,
    "real_port_heavy": 125,
    "real_port_light": 164,
    "real_ported_cells": 867,
    "real_straddle_cells": 32,
    "real_straddle_ports": 210,
    "real_strahler": 6,
    "skewed_port_heavy": 12,
    "skewed_port_light": 33,
    "skewed_strahler": 2,
    "status": "PASS",
}

PORT_HISTOGRAM = {0: 1681, 9: 1, 21: 90, 35: 50, 80: 51, 100: 645, 119: 30}


def check(cond, msg):
    if not cond:
        raise SystemExit("CHECK_FAIL: " + msg)


def patch_text():
    path = PACK / "mech_a_j_relaxation.patch"
    text = path.read_text(encoding="utf-8")
    check("\r" not in text, "patch has CR")
    for line in text.splitlines():
        if line.startswith("--- ") or line.startswith("+++ "):
            check("\t" not in line, "patch header has a timestamp: " + line)
            check(not line.startswith("--- /") and not line.startswith("+++ /"), "absolute patch path")
    for needle in PATCH_NEEDLES:
        check(needle in text, "patch missing: " + needle)
    check("165.0 * 165.0" not in text, "float radius product remains in the patch")
    return text


def leaves_digest():
    path = PACK / "cert_leaves.json"
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    check(digest == LEAVES_SHA256, "leaves sha256 " + digest)
    return digest


def hundredths(num, den):
    return (num * 10000 + den // 2) // den


def exterior_ports():
    import json

    rows = json.loads((PACK / "cert_leaves.json").read_text(encoding="utf-8"))["leaves"]
    ported = []
    for level, i, j, weight in rows:
        rho = (i * oracle.H0) / (1 << level)
        zee = (j * oracle.H0) / (1 << level)
        kind = oracle.cell_kind(level, i, j)
        check(oracle.dyadic_outside(rho, zee) == (kind == "exterior"), "dyadic mesh class")
        if kind == "exterior" and weight:
            check(weight == 21, "exterior cell weight")
            ported.append((level, i, j))
    check(len(ported) == 27, "exterior ported cells %s" % len(ported))
    check(hundredths(75022, 75799) == 9897, "interior share")
    check(hundredths(210, 75799) == 28, "straddle share")
    check(hundredths(567, 75799) == 75, "exterior share")
    sums = STREAM / "real_hf" / "SHA256SUMS"
    if not sums.is_file():
        return
    keys = set(ported)
    bands = {}
    for line in sums.read_text(encoding="utf-8").splitlines():
        parts = line.split()
        if len(parts) != 2 or not parts[1].startswith("count/ports/") or not parts[1].endswith(".npz"):
            continue
        bits = parts[1].split("/")
        folder = bits[2]
        level, i, j = (int(piece) for piece in bits[3][:-4].split("_"))
        if (level, i, j) not in keys:
            continue
        bands[folder] = bands.get(folder, 0) + 1
    check(len(bands) == 21, "exterior bands %s" % len(bands))
    check(min(bands) == "040" and max(bands) == "114", "band span")
    check(set(bands.values()) == {27}, "files in each exterior band")


def histogram():
    import json

    rows = json.loads((PACK / "cert_leaves.json").read_text(encoding="utf-8"))["leaves"]
    counts = {}
    for row in rows:
        weight = row[3]
        counts[weight] = counts.get(weight, 0) + 1
    check(counts == PORT_HISTOGRAM, "port histogram %s" % counts)
    check(sum(weight * count for weight, count in counts.items()) == 75799, "histogram sum")


def scan_asserts(paths):
    for path in paths:
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=path.name)
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                check(False, "bare assert in %s:%s" % (path.name, node.lineno))


def scan_home(paths):
    needle = "/" + "home" + "/"
    for path in paths:
        text = path.read_text(encoding="utf-8", errors="replace")
        check(needle not in text, "host path in " + path.name)


def owned_files():
    names = []
    for path in sorted(PACK.iterdir()):
        if path.suffix in {".py", ".md", ".json", ".patch"} and path.is_file():
            names.append(path)
    for name in ("tier3_stream.py", "TIER3.md"):
        path = STREAM / name
        check(path.is_file(), "missing " + name)
        names.append(path)
    return names


def dry_run_if_requested():
    repo = os.environ.get("NS_REPO")
    if not repo:
        return "skipped"
    root = Path(repo)
    check(root.is_dir(), "NS_REPO is not a directory")
    probe = root / "certificate" / "nsorbit" / "weights" / "functions.py"
    check(probe.is_file(), "NS_REPO has no certificate tree")
    proc = subprocess.run(
        ["patch", "-p1", "--dry-run", "--batch", "-i", str(PACK / "mech_a_j_relaxation.patch")],
        cwd=str(root),
        capture_output=True,
        text=True,
    )
    check(proc.returncode == 0, "patch dry-run failed\n" + proc.stdout + proc.stderr)
    return "applied-dry-run"


def main():
    patch_text()
    leaves_digest()
    histogram()
    exterior_ports()
    report = planner.run()
    again = planner.run()
    check(report == again, "planner report changed between runs")
    check(sorted(report) == sorted(PINS), "report keys %s" % sorted(report))
    for key, expected in PINS.items():
        check(report[key] == expected, "%s=%s" % (key, report[key]))
    files = owned_files()
    scan_asserts([path for path in files if path.suffix == ".py"])
    scan_home(files)
    mode = dry_run_if_requested()
    print("leaves_sha256=" + LEAVES_SHA256)
    print("ns_repo=" + mode)
    print("status=PASS")


if __name__ == "__main__":
    main()
