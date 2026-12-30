"""Record deterministic three-mode CPU checks and enforce resource and source constraints."""
import ast
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time


HERE = Path(__file__).resolve().parents[1]


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def main():
    for path in HERE.rglob("*.py"):
        tree = ast.parse(path.read_bytes(), filename=str(path))
        require(not any(isinstance(node, ast.Assert) for node in ast.walk(tree)), f"bare assert in {path}")
    env = dict(os.environ, CUDA_VISIBLE_DEVICES="", HF_HUB_OFFLINE="1", PYTHONDONTWRITEBYTECODE="1")
    modes = {"normal": ["-I", "-B"], "opt": ["-I", "-O", "-B"],
             "werror": ["-I", "-B", "-W", "error"]}
    commands = {"dry": ["pilot_a2_stage1_v1_1.py", "--dry-run"], "zoo": ["zoo_replay_a2_v1_1.py", "--fixtures"]}
    receipt = {}
    for kind, command in commands.items():
        identical = None
        receipt[kind] = {}
        for mode, flags in modes.items():
            start = time.monotonic()
            proc = subprocess.run([sys.executable, *flags, *command], cwd=HERE, env=env,
                                  capture_output=True, timeout=10)
            elapsed = time.monotonic() - start
            # This cumulative child maximum bounds every child observed so far.
            rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
            require(proc.returncode == 0 and not proc.stderr, f"{kind}/{mode}: {proc.stderr.decode()}")
            require(json.loads(proc.stdout)["status"] == "PASS", f"{kind}/{mode}: verification failed")
            require(identical in (None, proc.stdout), f"{kind}/{mode}: output drift")
            require(elapsed < 10 and rss < 500 * 1024, f"{kind}/{mode}: resource gate")
            identical = proc.stdout
            (HERE / "checks_gpu_v1_1" / f"{kind}_{mode}.json").write_bytes(proc.stdout)
            receipt[kind][mode] = dict(seconds=round(elapsed, 4), peak_rss_upper_bound_kib=rss,
                                       sha256=hashlib.sha256(proc.stdout).hexdigest())
    (HERE / "checks_gpu_v1_1" / "verification.json").write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    main()
