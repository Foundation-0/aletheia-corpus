"""Convert the terminal HF log and inspection into a local, weights-free receipt."""
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path


D = Path(__file__).resolve().parent
JOB = "6b212f6db9ed41260c180d4f"
SPEC = "994633b3a5b05d73c90b34d9d7244c2ed5829fba4e927a2985d1c9f3a3ae017b"
PLAN = {"fp16": None, "int2": .01, "rect": .01, "e8p01": .01,
        "ternary": .01, "e8p15": .15, "e8pTiny": .000001}
TARGETS = 8192


def require(ok, why):
    if not ok:
        raise ValueError(why)


def phase(m, tokens=None):
    t, w, wh = m["seconds"], m["watts"], m["wh"]
    require(all(math.isfinite(v) and v > 0 for v in (t, w, wh)) and m["samples"] >= 2,
            "invalid NVML record")
    require(math.isclose(wh * 3600, t * w, rel_tol=1e-10), "NVML units")
    return dict(wall_s=t, nvml_avg_power_w=w, energy_wh_run=wh,
                energy_j_per_tok=None if tokens is None else wh * 3600 / tokens,
                nvml_samples=m["samples"])


def main():
    job, = json.loads((D / "w5_inspect.json").read_bytes())
    require(job["id"] == JOB and job["flavor"] == "l4x1" and job["retry"] == 0,
            "wrong job, flavor or retry count")
    cmd = ["hf", "jobs", "run", "--name", job["name"], "--flavor", job["flavor"], "--timeout",
           "15m", "--attempts", "1", "--detach", "--json"]
    for k, v in sorted(job["environment"].items()):
        cmd.extend(["--env", f"{k}={v}"])
    cmd.extend(["--", job["docker_image"], *job["command"]])
    require(hashlib.sha256(json.dumps(cmd).encode()).hexdigest() == SPEC, "remote spec mismatch")
    status = job["status"]["stage"]
    require(status in {"COMPLETED", "ERROR", "CANCELED", "TIMEOUT", "TIMEOUT_EXCEEDED"},
            f"not a recognized terminal state: {status}")
    log = (D / "w5_job.log").read_bytes()
    lines = log.decode().splitlines()
    arms = {arm: None for arm in PLAN}
    phases, calib = [], None
    for line in lines:
        tag, _, payload = line.partition(" ")
        if tag == "CALIBRATION":
            require(calib is None, "duplicate calibration")
            calib = json.loads(payload)
            require((calib["sequences"], calib["length"]) == (128, 512), "calibration set")
            calib["meter"] = phase(calib["meter"], 128 * 512)
            phases.append(calib["meter"])
        elif tag == "ARM":
            r = json.loads(payload)
            arm = r["arm"]
            require(arm in PLAN and arms[arm] is None and r.get("a") == PLAN[arm],
                    "unexpected arm, damping or duplicate")
            require(r["targets"] == TARGETS and isinstance(r["top1"], int)
                    and 0 <= r["top1"] <= TARGETS and math.isfinite(r["kl"]) and r["kl"] >= 0
                    and math.isfinite(r["ppl"]) and r["ppl"] >= 1, "invalid scores")
            if arm == "fp16":
                require(r["kl"] == 0 and r["top1"] == TARGETS and r["quant"] is None,
                        "baseline self-comparison")
            else:
                require(calib is not None and arms["fp16"] is not None, "missing reference")
                r["quant"] = phase(r["quant"])
                phases.append(r["quant"])
            r["score"] = phase(r["score"], TARGETS)
            phases.append(r["score"])
            arms[arm] = r
    if status == "COMPLETED":
        require(all(arms.values()) and "COMPLETE" in lines, "missing completed arm or end marker")
    primary = arms["e8p01"]
    gate = "NOT EVALUABLE"
    if primary and arms["int2"] and arms["rect"]:
        beats = all(primary[metric] < arms[ctrl][metric]
                    for metric in ("ppl", "kl") for ctrl in ("int2", "rect"))
        gate = ("PASS" if primary["ppl"] < 60 else "PARTIAL") if beats else "FALSIFIED"
    seconds = job["durations"].get("running_secs")
    price = None if seconds is None else Fraction(seconds, 4500)
    metered_wh = math.fsum(p["energy_wh_run"] for p in phases)
    metered_secs = math.fsum(p["wall_s"] for p in phases)
    prior = json.loads((D / "hf_job_live_results.json").read_bytes())["A"]["pc"]["ppl"]
    result = dict(job_id=JOB, url=job["url"], status=job["status"], flavor=job["flavor"],
                  attempts=1, retries=job["retry"], timeout_s=900, spec_sha256=SPEC,
                  log_sha256=hashlib.sha256(log).hexdigest(), hf_durations_s=job["durations"],
                  usd_per_hour=.80, estimated_usd_exact=None if price is None else str(price),
                  estimated_usd=None if price is None else float(price), invoiced_usd=None,
                  dataset="WikiText-2 raw test", model="HuggingFaceTB/SmolLM2-360M",
                  planned_targets_per_arm=TARGETS, damping_plan=PLAN, arms=arms, calibration=calib,
                  last_nonempty_log_line=next((s for s in reversed(lines) if s.strip()), None),
                  metered_intervals=dict(count=len(phases), seconds=metered_secs if phases else None,
                                         energy_wh_run=metered_wh if phases else None,
                                         nvml_avg_power_w=metered_wh*3600/metered_secs if phases else None),
                  full_job_nvml_avg_power_w=None, full_job_energy_wh_run=None,
                  energy_scope="Only emitted calibration, quantization and scoring windows; "
                               "J/token is per target for scoring, per training input for calibration, "
                               "and undefined for quantization.",
                  kill_gate=gate, gate_arm="e8p01", controls=["int2", "rect"],
                  previous_no_feedback_e8p16_ppl=prior,
                  prior_to_primary_ppl_ratio=prior/primary["ppl"] if primary else None,
                  local_checkpoint_downloads=0)
    (D / "w5_results.json").write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    main()
