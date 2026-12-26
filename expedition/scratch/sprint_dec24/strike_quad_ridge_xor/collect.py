"""Fetch only the public-safe timing fields and structured numerical events."""

import hashlib
import json
import os
import subprocess
import sys
from datetime import datetime
from pathlib import Path

os.chdir(Path(__file__).resolve().parent)
assert os.environ.get("CUDA_VISIBLE_DEVICES") == ""
submission = json.loads(Path("submission.json").read_text())
(job,) = submission["ids"]


def inspect():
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
            "flavor",
            "retry",
            "created_at",
            "started_at",
            "finished_at",
            "docker_image",
        )
    }
    meta["stage"] = data["status"]["stage"]

    def elapsed(a, b):
        return (
            datetime.fromisoformat(meta[b]) - datetime.fromisoformat(meta[a])
        ).total_seconds()

    if meta.get("started_at"):
        meta["queue_seconds"] = elapsed("created_at", "started_at")
        if meta.get("finished_at"):
            run = elapsed("started_at", "finished_at")
            meta.update(
                runtime_seconds=run, rate_USD_hour=0.80, estimated_USD=run * 0.8 / 3600
            )
    return meta


meta = inspect()
print(meta)
if not meta["started_at"] or "--status" in sys.argv:
    sys.exit()
logs = subprocess.check_output(["hf", "jobs", "logs", job], text=True)
events = [json.loads(line[3:]) for line in logs.splitlines() if line.startswith("QX ")]
# The runner prints small per-head diagnostics to HF stdout. Keep only metrics,
# never scalar parameter arrays, in the durable numerical record.
for event in events:
    if event["event"] == "lm":
        event.pop("gates", None)
        event.pop("initial", None)
if not events or any(e["event"] == "error" for e in events):
    print("\n".join(s for s in logs.splitlines() if not s.startswith("QX "))[-1200:])
if events:
    assert (
        events[0]["source"]
        == submission["source"]
        == hashlib.sha256(Path("strike.py").read_bytes()).hexdigest()
    )
    print("Events", len(events), "Last", str(events[-1])[:280])
    print(
        "LM",
        [
            (e["kind"], e["seed"], e["L"], round(e["train_s"], 1))
            for e in events
            if e["event"] == "lm"
        ][-4:],
    )
    print("Faults", [e for e in events if e["event"] == "error"][:3])
    if meta.get("finished_at"):
        Path("job.json").write_text(json.dumps(meta, indent=2) + "\n")
        Path("events.jsonl").write_text(
            "".join(json.dumps(e, separators=(",", ":")) + "\n" for e in events)
        )
