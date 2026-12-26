"""Repeat Stage-1 in isolated modes without changing any primary measurement."""
import argparse
import ast
import hashlib
import json
import os
import platform
import resource
import subprocess
import sys
from pathlib import Path


HERE = Path(__file__).resolve().parent


def stable(script, value):
    if script == "recall":
        for row in value["results"].values():
            row.pop("us")
    if script == "cpu_decode":
        for name in ("seconds", "tok_s", "sweep_seconds", "logical_GBs", "joules_per_token", "maxrss_KiB"):
            value.pop(name)
    return value


def run(repo, stage):
    os.environ.update(CUDA_VISIBLE_DEVICES="", OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1",
                      MKL_NUM_THREADS="1")
    cap = 850000*1024
    resource.setrlimit(resource.RLIMIT_AS, (cap, cap))
    for path in HERE.glob("*.py"):
        if any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(path.read_bytes()))):
            raise ValueError("bare assert in "+path.name)
    runs = []
    for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
        checked = {}
        for script, receipt, args in [
            ("oracle", "oracle", []), ("recall", "recall", []),
            ("cpu_decode", "cpu", [repo, stage]), ("gates", "stage1_verdict", []),
            ("hf_stage2_hone_e8_scale3", None, ["--plan"])
        ]:
            cmd = [sys.executable, *flags, HERE/(script+".py"), *args]
            result = stable(script, json.loads(subprocess.check_output(cmd, timeout=180)))
            if receipt:
                ref = stable(script, json.loads((HERE/(receipt+".json")).read_text()))
                if result != ref:
                    raise ValueError(f"{script} mode mismatch: {flags}")
            payload = json.dumps(result, sort_keys=True, separators=(",", ":")).encode()
            checked[script] = hashlib.sha256(payload).hexdigest()
        runs.append(dict(flags=flags, stable_sha256=checked))
    if not all(row["stable_sha256"] == runs[0]["stable_sha256"] for row in runs):
        raise ValueError("isolated interpreter drift")
    rss = max(resource.getrusage(kind).ru_maxrss for kind in (resource.RUSAGE_CHILDREN, resource.RUSAGE_SELF))
    if rss >= 1024**2:
        raise ValueError("RSS limit exceeded")
    return dict(status="PASS", modes_passed=len(runs), runs=runs, python=platform.python_version(),
                child_or_self_peak_KiB=rss, process_address_space_limit_KiB=cap//1024)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("repo", type=Path)
    p.add_argument("checkpoint_dir", type=Path)
    a = p.parse_args()
    print(json.dumps(run(a.repo, a.checkpoint_dir), indent=2))
