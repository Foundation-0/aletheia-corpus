"""Recompute aggregates, gate decisions and device energy from stored observations."""
import csv
import hashlib
import json
import math
from pathlib import Path
from statistics import mean, stdev

ROOT = Path(__file__).resolve().parent
FIELDS = ("mean_forgetting_pos", "mean_forgetting_raw", "final_task_gain",
          "final_avg_loss", "final_task_loss", "mean_abs_curvature_cos")


def require(condition, context):
    if not condition:
        raise ValueError(context)


def compare(x, y, label):
    require(math.isclose(x, y, rel_tol=1e-10, abs_tol=1e-12), (label, x, y))


def sha(path):
    return hashlib.sha256((ROOT / path).read_bytes()).hexdigest()


def energy(entry, track):
    m = entry["telemetry"]
    require(m["trace"] == f"receipts/soca_{track}_gpu_nvml.csv", "trace filename")
    require(m["sha256"] == sha(m["trace"]), "trace checksum")
    with (ROOT / m["trace"]).open() as stream:
        data = [tuple(map(int, row)) for row in list(csv.reader(stream))[1:]]
    require(len(data) == m["samples"] >= 2, "sample count")
    require(all(w > 0 and used > 0 for _, w, used in data), "empty NVML reading")
    dt = [b[0]-a[0] for a, b in zip(data, data[1:])]
    require(min(dt) > 0, "timestamps")
    seconds = sum(dt) / 1e9
    joules = math.fsum(t * (data[i][1] + data[i+1][1]) / 2e12 for i, t in enumerate(dt))
    peak = max(row[2] for row in data) / 2**20
    for key, x in zip(("wall_seconds", "energy_j", "energy_wh_run", "nvml_avg_power_w",
                       "sampled_device_peak_mib"), (seconds, joules, joules/3600, joules/seconds, peak)):
        compare(m[key], x, key)
    require(0 < entry["peak_allocated_mib"] <= entry["peak_reserved_mib"] < 6656 and peak < 6656,
            "memory ceiling")
    require(entry["exit_allocated_bytes"] == 0 and entry["status"] == "complete", "teardown")
    print(track, len(data), "samples, max interval (ms)", max(dt)/1e6, "J", joules, "peak MiB", peak)


def scores(run):
    L = run["loss_matrix"]
    require(all(len(row) == len(L) for row in L), "loss matrix")
    diffs = [L[-1][i]-row[i] for i, row in enumerate(L[:-1])]
    cos = run["curvature_cos"]
    require(len(cos) == len(diffs) and all(abs(x) <= 1.00001 for x in cos), "cosines")
    values = (mean(max(0., d) for d in diffs), mean(diffs), run["base_task_losses"][-1]-L[-1][-1],
              mean(L[-1]), L[-1][-1], mean(map(abs, cos)))
    for name, value in zip(FIELDS, values, strict=True):
        compare(run[name], value, name)
    return values


def verify(track, entry):
    require(entry["hf_hub_offline"] == "1" and "3080" in entry["device"], "environment")
    require(entry["script_sha256"] == sha("gpu_bench_soca_continual.py"), "source checksum")
    energy(entry, track)
    r = entry["tracks"][track]
    cfg, runs = r["config"], r["runs_by_arm"]
    a = track == "A"
    seeds = [17, 29, 43, 71, 101] if a else [17, 29, 43]
    nt, depth, count, steps, batch, length = (4, 6, 86016, 220, 64, 44) if a else (3, 24, 3096576, 75, 8, 255)
    require(cfg["seeds"] == seeds and len(runs) == 9, "coverage")
    require(cfg["task_steps"] == steps and cfg["batch_size"] * cfg["grad_accum"] == batch, "training budget")
    base_steps = 180*len(seeds) if a else 0
    train_steps = len(seeds)*len(runs)*steps*nt
    require(r["total_steps"] == entry["telemetry"]["steps"] == base_steps+train_steps, "total steps")
    require(r["total_tokens"] == entry["telemetry"]["tokens"] ==
            base_steps*64*47+train_steps*batch*length, "training targets")
    seq, primary = runs["seq_lora"], runs["soca_viterbi"]
    for arm, rows in runs.items():
        require([x["seed"] for x in rows] == seeds, "pairing")
        for x, ref in zip(rows, seq, strict=True):
            require(len(x["loss_matrix"]) == len(x["plans"]) == nt, "tasks")
            require(x["base_task_losses"] == ref["base_task_losses"], "base losses")
            require(x["expected_adapter_params"] == count, "parameters")
            for plan in x["plans"]:
                ranks = plan["ranks"]
                require(len(ranks) == depth and sum(ranks) == 8*depth and
                        set(ranks) <= {0, 4, 8, 12, 16}, "rank budget")
                if arm not in {"soca_viterbi", "soca_tail_max"}:
                    require(set(ranks) == {8}, "uniform ranks")
        for key, vals in zip(FIELDS, zip(*map(scores, rows)), strict=True):
            reported = r["summary"][arm][key]
            compare(mean(vals), reported["mean"], arm+" "+key)
            compare(stdev(vals), reported["sd"], key+" sd")
    for arm, val in cfg["ewc_validation"].items():
        name = "ewc_diag_lora" if arm == f'ewc_{cfg["selected_lambda"]:g}' else arm
        compare(val, mean(mean(row["validation_losses"]) for row in runs[name]), "validation")
    require(min(cfg["ewc_validation"], key=cfg["ewc_validation"].get) ==
            f'ewc_{cfg["selected_lambda"]:g}', "selection")
    require(all(x["lambda_ewc"] == cfg["selected_lambda"] for x in runs["ewc_diag_lora"]), "strength")

    def avg(group, key):
        return mean(x[key] for x in group)

    def wins(baseline):
        return sum(x["final_avg_loss"] < y["final_avg_loss"] for x, y in zip(primary, runs[baseline], strict=True))

    g = r["kill_gates"]
    factor = avg(seq, FIELDS[0])/max(avg(primary, FIELDS[0]), 1e-6)
    gain = avg(seq, FIELDS[2])
    retention = avg(primary, FIELDS[2])/gain if gain > 0 else None
    compare(factor, g["gate1_forgetting_reduction_ge_3x"]["ratio"], "forgetting ratio")
    if gain > 0:
        compare(retention, g["gate4_plasticity_retention_ge_60pct"]["ratio"], "retention")
    threshold = 4 if a else 3
    passed = [factor >= 3, wins("ewc_diag_lora") >= threshold, wins("rand_subspace_lora") >= threshold,
              retention is not None and retention >= .6]
    for i, decision in enumerate(passed, 1):
        key, = [k for k in g if k.startswith(f"gate{i}_")]
        require(g[key]["pass"] == decision, key)
    for arm, key in [("ewc_diag_lora", "gate2_beats_ewc_diag_paired"),
                     ("rand_subspace_lora", "gate3_beats_rand_subspace_null_paired"),
                     ("seq_lora", "diagnostic_wins_vs_seq_lora"), ("soca_uniform", "diagnostic_wins_vs_uniform")]:
        require(g[key]["wins"] == wins(arm), key)
    require(r["verdict"] == ("PASS" if all(passed) else "FAIL"), "verdict")
    print(track, "verified", r["verdict"], passed, "forgetting factor", factor, "retention", retention)


if __name__ == "__main__":
    doc = json.loads((ROOT / "STAGE1_VERDICT.json").read_text())
    for letter in ("A", "B"):
        verify(letter, doc[f"soca_{letter}_gpu"])
