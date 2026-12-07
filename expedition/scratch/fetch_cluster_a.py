#!/usr/bin/env python3
"""Read-only fetcher for Foundation-0/hist0ria PR #1, bayt-al-hikma PR #27, incentre-lattices PR #114."""
from __future__ import annotations

import base64
import json
import subprocess
import sys
from pathlib import Path

CACHE_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/cluster_a_cache")

TARGETS = [
    (
        "hist0ria_pr1",
        "Foundation-0/hist0ria",
        "ca267752d1b448375509c510ddf649923c20533e",
        [
            "README.md",
            "METHOD.md",
            "atlas/README.md",
            "atlas/houses.md",
            "atlas/operators.md",
            "atlas/records.md",
            "excavations/other-houses/README.md",
            "excavations/other-houses/REPORT.md",
            "excavations/other-houses/other_houses_certificate.json",
            "excavations/other-houses/test_verify_other_houses.py",
            "excavations/other-houses/verify_other_houses.py",
            "excavations/transformed-fits/README.md",
            "excavations/transformed-fits/REPORT.md",
            "excavations/transformed-fits/run_law2b_gate.py",
            "excavations/transformed-fits/test_verify_transformed_fits.py",
            "excavations/transformed-fits/transformed_fits_certificate.json",
            "excavations/transformed-fits/verify_transformed_fits.py",
        ],
    ),
    (
        "hist0ria_main",
        "Foundation-0/hist0ria",
        "9c189d9259373dc67401316b09a7061b53ce0f73",
        ["README.md"],
    ),
    (
        "bayt_pr27",
        "Foundation-0/bayt-al-hikma",
        "e9459d12da073830e622621541dfe7c2baa4ff2e",
        [
            ".github/workflows/verify-kashi-polygon-acceleration.yml",
            "studies/kashi-polygon-acceleration/README.md",
            "studies/kashi-polygon-acceleration/kashi_acceleration_certificate.json",
            "studies/kashi-polygon-acceleration/kashi_acceleration_oracle.py",
            "studies/kashi-polygon-acceleration/test_kashi_acceleration_r5.py",
            "studies/kashi-polygon-acceleration/verify_kashi_acceleration.py",
        ],
    ),
    (
        "incentre_pr114",
        "Foundation-0/incentre-lattices",
        "0e425763bba6a72e7887dc264cf65d21863f38eb",
        [
            "studies/nine-chapters-and-tangent-spheres/README.md",
            "studies/nine-chapters-and-tangent-spheres/certificate.json",
            "studies/nine-chapters-and-tangent-spheres/historical_checks.py",
            "studies/nine-chapters-and-tangent-spheres/test_historical_checks.py",
        ],
    ),
]


def fetch_blob(repo: str, ref: str, rel_path: str) -> bytes:
    """Fetch a single file blob via standalone gh api call."""
    endpoint = f"repos/{repo}/contents/{rel_path}?ref={ref}"
    proc = subprocess.run(
        ["gh", "api", endpoint],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"gh api failed for {endpoint}: {proc.stderr.strip()}")
    payload = json.loads(proc.stdout)
    encoding = payload.get("encoding")
    if encoding != "base64":
        raise RuntimeError(f"Unexpected encoding {encoding!r} for {endpoint}")
    return base64.b64decode(payload["content"])


def main() -> int:
    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    summary = []
    for label, repo, ref, paths in TARGETS:
        for rel_path in paths:
            data = fetch_blob(repo, ref, rel_path)
            dest = CACHE_DIR / label / rel_path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
            summary.append((label, rel_path, len(data)))
    for label, rel_path, size in summary:
        print(f"{label}\t{size}\t{rel_path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
