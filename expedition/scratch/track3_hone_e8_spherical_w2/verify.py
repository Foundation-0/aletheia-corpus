"""Repeat deterministic measurements under the three Stage-1 isolated modes."""
import hashlib
import json
import os
import platform
import subprocess
import sys
from pathlib import Path


HERE = Path(__file__).resolve().parent
CASES = (("shaping.py", "shaping.json", []), ("traffic.py", "traffic.json", []),
         ("core.py", "core.json", []), ("hf_stage2.py", "worker_check.json", ["--cpu-codec-check"]))
OBSERVATIONS = {"token_s", "cache_displaced_sweep", "warm_sweeps", "median_warm_s", "logical_GB_s"}


def stable(script, x):
    return ({k: {i: j for i, j in m.items() if i not in OBSERVATIONS} for k, m in x.items()}
            if script == "core.py" else x)


def run():
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", MKL_NUM_THREADS="1",
               CUDA_VISIBLE_DEVICES="")
    runs = []
    for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
        row = {}
        for script, filename, args in CASES:
            expected = stable(script, json.loads((HERE/filename).read_text()))
            got = stable(script, json.loads(subprocess.check_output(
                [sys.executable, *flags, HERE/script, *args], env=env, timeout=480)))
            if got != expected:
                raise ValueError(f"{script} diverged from primary: {flags}")
            row[script] = hashlib.sha256(json.dumps(got, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        runs.append({"flags": flags, "semantic_sha256": row})
    return dict(python=platform.python_version(), modes=runs, result="PASS")


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
