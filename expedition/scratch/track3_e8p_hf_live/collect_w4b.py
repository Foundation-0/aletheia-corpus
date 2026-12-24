"""Collect the two saved HF attempts without importing the model worker."""
import base64
import gzip
import hashlib
import json
import math
import shlex
from pathlib import Path


HERE = Path(__file__).resolve().parent
A = ("fp16", "ternary", "int2", "rect", "e8p16", "pc", "hybrid", "none")
B = ("dense", "ternary", "e8p16")
RATE = 0.80


def require(value, message):
    if not value:
        raise ValueError(message)


def collect():
    jobs, logs = [], []
    arms = {"A": {}, "B": {}}
    remote = None
    for i in (1, 2):
        job, = json.loads((HERE / f"hf_job_live_inspect_{i}.json").read_bytes())
        sub = json.loads((HERE / f"submission_live_{i}.json").read_bytes())
        log = (HERE / f"hf_job_live_{i}.log").read_bytes()
        require(job["id"] == sub["id"] and job["flavor"] == "l4x1", "job identity")
        require(job["status"]["stage"] in ("COMPLETED", "ERROR", "CANCELED", "TIMEOUT"), "job still open")
        require(job["command"][:2] == ["bash", "-ec"], "container argv")
        worker = gzip.decompress(base64.b64decode(shlex.split(job["command"][2])[1]))
        logs.extend([f"===== Attempt {i}: {sub['url']} =====\n".encode(), log, b"\n"])
        duration = job["durations"]
        jobs.append(dict(job_id=job["id"], url=sub["url"], flavor=job["flavor"],
                         image=job["docker_image"], status=job["status"],
                         created_at=job["created_at"], started_at=job.get("started_at"),
                         finished_at=job.get("finished_at"), hf_durations_s=duration,
                         timeout_s=900, attempts_requested=1, rate_usd_per_hour=RATE,
                         estimated_compute_usd=duration["running_secs"] * RATE / 3600,
                         worker_sha256=hashlib.sha256(worker).hexdigest(),
                         log_sha256=hashlib.sha256(log).hexdigest()))
        for line in log.decode().splitlines():
            tag, _, payload = line.partition(" ")
            if tag == "RESULT":
                require(i == 2 and remote is None, "unexpected final record")
                remote = json.loads(payload)
            elif tag in arms:
                obj = json.loads(payload)
                require(i == 2 and len(obj) == 1 and not (obj.keys() & arms[tag]), "duplicate/unexpected arm")
                arms[tag].update(obj)

    if remote is not None:
        require(remote["A"] == arms["A"] and remote["B"] == arms["B"], "final vs per-arm records")
        require(arms["A"].keys() == set(A) and arms["B"].keys() == set(B), "missing arm in RESULT")
        require(remote["seed"] == 71512 and remote["model_revision"] == "f8027fd0eaeea54caa13c31d31b9fdc459c38b49"
                and remote["data_revision"] == "b08601e04326c79dfdd32d625aee71d232d685c3", "protocol mismatch")
    enriched = {key: {} for key in arms}
    for group, names, tokens in (("A", A, 8192), ("B", B, 76800)):
        require(set(arms[group]) <= set(names), "unknown arm")
        for name in names:
            row = arms[group].get(name)
            if row is None:
                enriched[group][name] = None
                continue
            require(row["tokens"] == tokens and row["wall_s"] > 0 and row["nvml_samples"] >= 2, "meter counts")
            joules = tokens * row["energy_j_per_tok"]
            require(joules > 0 and math.isclose(joules, row["wall_s"] * row["nvml_avg_power_w"]), "power integral")
            require(math.isclose(tokens / row["wall_s"], row["tokens_per_s"]), "throughput units")
            if group == "A":
                require(math.isclose(math.exp(row["nll"]), row["ppl"]), "test perplexity")
                require(row["kl"] >= -1e-6 and 0 <= row["top1_match"] <= 1, "test fidelity")
                if name == "fp16":
                    require(row["kl"] == 0 and row["top1_match"] == 1, "baseline self-comparison")
            else:
                require(row["train_steps"] == 300 and row["val_tokens"] == 8192, "QAT budget")
                require(math.isclose(math.exp(row["val_loss"]), row["val_ppl"]), "validation perplexity")
            enriched[group][name] = dict(row, energy_wh_run=joules / 3600)
    a, b = arms["A"], arms["B"]
    verdict = {"A": "NOT_TESTED", "B": "NOT_TESTED"}
    if {"e8p16", "int2", "rect", "none"} <= a.keys():
        better = all(a["e8p16"][k] < a[alt][k] for k in ("ppl", "kl") for alt in ("int2", "rect"))
        verdict["A"] = "PASS" if better and a["e8p16"]["ppl"] < a["none"]["ppl"] else "FALSIFY"
    if set(B) == b.keys():
        require(len({r["init_sha256"] for r in b.values()}) == 1, "unmatched QAT initializations")
        verdict["B"] = "PASS" if b["e8p16"]["val_loss"] < b["ternary"]["val_loss"] else "FALSIFY"
    result = dict(attempts=jobs, A=enriched["A"], B=enriched["B"], remote_result=remote,
                  verdict=verdict, estimated_compute_usd=sum(j["estimated_compute_usd"] for j in jobs),
                  max_authorized_job_time_cost_usd=0.40, invoiced_cost_usd=None,
                  energy_wh_full_job=None, energy_scope="Per-arm energy_wh_run = metered J/token * tokens / 3600; A scoring and B training only. No whole-job meter.")
    (HERE / "hf_job_live.log").write_bytes(b"".join(logs))
    (HERE / "hf_job_live_results.json").write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    collect()
