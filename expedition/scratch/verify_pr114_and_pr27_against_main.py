#!/usr/bin/env python3
"""Read-only sandbox replay of bayt-al-hikma PR #27 and incentre-lattices PR #114 against main."""
from __future__ import annotations

import base64
import json
import shutil
import subprocess
import sys
from pathlib import Path

CACHE = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/cluster_a_cache")
SANDBOX = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/replay_sandbox")


def fetch_main_file(repo: str, rel_path: str, dest: Path) -> None:
    endpoint = f"repos/{repo}/contents/{rel_path}?ref=main"
    proc = subprocess.run(["gh", "api", endpoint], capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise RuntimeError(f"gh api failed for {endpoint}: {proc.stderr.strip()}")
    payload = json.loads(proc.stdout)
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(base64.b64decode(payload["content"]))


def run_cmd(cmd: list[str], cwd: Path) -> tuple[int, str, str]:
    proc = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True, check=False)
    return proc.returncode, proc.stdout.strip(), proc.stderr.strip()


def main() -> int:
    if SANDBOX.exists():
        shutil.rmtree(SANDBOX)

    bayt_box = SANDBOX / "bayt"
    shutil.copytree(CACHE / "bayt_pr27", bayt_box)
    for rel in (
        "veins-and-branches/bayt_al_hikma_veins_certifier.py",
        "veins-and-branches/bayt_al_hikma_veins_certificate.json",
    ):
        fetch_main_file("Foundation-0/bayt-al-hikma", rel, bayt_box / rel)

    inc_box = SANDBOX / "incentre"
    shutil.copytree(CACHE / "incentre_pr114", inc_box)
    for rel in (
        "research/1-mechanics.md",
        "research/2-chemistry.md",
        "results/radius-ratio/certificate.json",
    ):
        fetch_main_file("Foundation-0/incentre-lattices", rel, inc_box / rel)

    modes = [
        ["-I", "-B"],
        ["-I", "-O", "-B"],
        ["-I", "-B", "-W", "error"],
    ]

    print("=== BAYT PR #27 (against main veins-and-branches) ===")
    for m in modes:
        rc, out, err = run_cmd(
            [sys.executable, *m, "studies/kashi-polygon-acceleration/test_kashi_acceleration_r5.py"],
            bayt_box,
        )
        print(f"test {' '.join(m)}: rc={rc} out={out!r} err={err!r}")
        rc2, out2, err2 = run_cmd(
            [
                sys.executable,
                *m,
                "studies/kashi-polygon-acceleration/verify_kashi_acceleration.py",
                "--check",
                "studies/kashi-polygon-acceleration/kashi_acceleration_certificate.json",
            ],
            bayt_box,
        )
        print(f"verify {' '.join(m)}: rc={rc2} out={out2!r} err={err2!r}")

    print("=== INCENTRE PR #114 (against main mechanics/chemistry/radius-ratio) ===")
    for m in modes:
        rc, out, err = run_cmd(
            [sys.executable, *m, "studies/nine-chapters-and-tangent-spheres/test_historical_checks.py"],
            inc_box,
        )
        print(f"test {' '.join(m)}: rc={rc} out={out!r} err={err!r}")
        rc2, out2, err2 = run_cmd(
            [sys.executable, *m, "studies/nine-chapters-and-tangent-spheres/historical_checks.py", "--check"],
            inc_box,
        )
        print(f"verify {' '.join(m)}: rc={rc2} out={out2!r} err={err2!r}")

    return 0


if __name__ == "__main__":
    sys.exit(main())
