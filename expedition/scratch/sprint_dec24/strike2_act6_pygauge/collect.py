"""Capture plain HF logs and inspection metadata as JSON."""

import json
import os
import subprocess
import sys
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.chdir(Path(__file__).resolve().parent)
job = json.loads(Path("submission.json").read_text())["job_ids"][0]
if "--follow" in sys.argv:
    with Path("live.jsonl").open("w") as f:
        proc = subprocess.Popen(
            ["hf", "jobs", "logs", job, "--follow"],
            stdout=subprocess.PIPE,
            text=True,
            env={**os.environ, "PYTHONUNBUFFERED": "1"},
        )
        for line in proc.stdout:
            f.write(json.dumps(line) + "\n")
            f.flush()
        proc.wait()
info = json.loads(
    subprocess.check_output(["hf", "jobs", "inspect", job, "--format", "json"])
)[0]
Path("job.json").write_text(json.dumps(info, indent=2) + "\n")
print(info["status"], info.get("durations"))
logs = subprocess.check_output(["hf", "jobs", "logs", job], text=True)
live = (
    "".join(json.loads(x) for x in Path("live.jsonl").read_text().splitlines())
    if Path("live.jsonl").exists()
    else ""
)


def parse(s):
    return [json.loads(line[3:]) for line in s.splitlines() if line.startswith("S2 ")]


events = parse(logs)
if len(parse(live)) > len(events):
    logs = live
    events = parse(logs)
Path("logs.json").write_text(
    json.dumps(dict(job_id=job, raw=logs, events=events), indent=2) + "\n"
)
print(len(events), logs[-500:])
