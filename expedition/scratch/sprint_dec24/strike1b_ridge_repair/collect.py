"""Capture official metadata and logs. Run with CUDA_VISIBLE_DEVICES=''."""

from datetime import datetime, timedelta
from fractions import Fraction
from pathlib import Path
import json, os, subprocess, sys

assert os.environ.get("CUDA_VISIBLE_DEVICES") == ""
os.chdir(Path(__file__).resolve().parent)
submission = json.loads(Path("submission.json").read_text())
(job,) = submission["ids"]
(data,) = json.loads(
    subprocess.check_output(["hf", "jobs", "inspect", job, "--format", "json"])
)
assert (
    data["flavor"] == "l4x1"
    and data["retry"] == 0
    and data["docker_image"] == submission["image"]
)
meta = {
    k: data.get(k)
    for k in (
        "id",
        "url",
        "name",
        "docker_image",
        "flavor",
        "retry",
        "created_at",
        "started_at",
        "finished_at",
        "durations",
        "status",
        "volumes",
    )
}
print(meta["status"], meta["durations"])
if not meta.get("finished_at"):
    sys.exit(0)
if meta.get("started_at"):
    us = (
        datetime.fromisoformat(meta["finished_at"])
        - datetime.fromisoformat(meta["started_at"])
    ) // timedelta(microseconds=1)
    cost = Fraction(us, 4500000000)
    meta.update(
        runtime_s=us / 1000000,
        rate_USD_h=0.80,
        prorated_USD=float(cost),
        exact_prorated_USD=str(cost),
        invoice_USD=None,
        timeout="30m",
    )
Path("job.json").write_text(json.dumps(meta, indent=2) + "\n")
logs = subprocess.check_output(["hf", "jobs", "logs", job], text=True)
Path("job.log").write_text(logs)
rows = [json.loads(line[4:]) for line in logs.splitlines() if line.startswith("S1B ")]
print("Events", len(rows))
if rows:
    print(rows[-1])
