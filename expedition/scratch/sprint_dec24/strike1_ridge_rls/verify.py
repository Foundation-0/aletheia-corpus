"""Rebuild the decision from measurements, without a GPU or torch."""

import hashlib
import itertools
import json
import sys
from pathlib import Path
from statistics import mean, median

root = Path(__file__).resolve().parent
seeds = [17, 29, 43]
rhos = [0.0, 0.8, 0.95]


def require(test, what):
    if not test:
        raise RuntimeError(what)


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def read(name):
    def reject(v):
        raise ValueError(v)

    return json.loads((root / (name + ".json")).read_text(), parse_constant=reject)


def validate_meter(name, data, dependencies):
    n = data["nvml"]
    trace = read(name + "_nvml")
    require(len(trace) == n["samples"] > 2, name)
    require(
        all(a[0] < b[0] and a[1] > 0 for a, b in itertools.pairwise(trace)),
        "clock or power",
    )
    duration = (trace[-1][0] - trace[0][0]) * 1e-9
    joules = sum(
        (b[0] - a[0]) * (a[1] + b[1]) * 5e-13 for a, b in itertools.pairwise(trace)
    )
    require(duration == n["seconds"] and joules == n["energy_j"], "trace")
    require(joules / duration == n["nvml_avg_power_w"], "watts")
    require(
        max(r[2] for r in trace) / 2**20 == n["peak_vram_mb"] < 8192, "device memory"
    )
    require("3080 Laptop" in data["device"] and data["weights"] == 0, "device")
    for p in dependencies + ["device", "runtime", "ops"]:
        file = p + ".py"
        require(digest(root / file) == data["source_hashes"][file], file)


def table(data, kinds, lengths=None):
    rows = data["rows"]
    key = lambda r: (r["seed"], r["kind"], r.get("L"))
    index = {key(r): r for r in rows}
    require(
        len(index) == len(rows)
        and set(index) == set(itertools.product(seeds, kinds, lengths or [None])),
        "incomplete matrix",
    )
    if lengths is None:
        require(
            len({r["parameters"] for r in rows}) == 1
            and 1_500_000 <= rows[0]["parameters"] <= 3_000_000,
            "parameter match",
        )
    return index


def verdict():
    require(
        not any(
            p.suffix in {".pt", ".pth", ".safetensors", ".bin", ".ckpt"}
            for p in root.rglob("*")
        ),
        "weights",
    )
    inputs = {
        "gate1_streaming": ["geometry"],
        "gate2_mqar": ["recall", "models"],
        "gate3_cpython": ["language", "corpus", "models"],
        "gate4_bench": ["bench", "models"],
    }
    runs = [read(k) for k in inputs]
    for (name, dependencies), data in zip(inputs.items(), runs):
        validate_meter(name, data, dependencies)
    first, second, third, fourth = runs
    cpu = read("cpu_tests")
    require(
        len(cpu["detected"]) >= 6 and all(cpu["detected"].values()), "fault detection"
    )
    require(
        all(cpu["gradchecks"].values())
        and all(r["mutations_max"] == 0 and r["max_abs"] < 1e-9 for r in cpu["checks"]),
        "CPU parity",
    )
    require(
        cpu["mutations"] == sum(x["cuts"] for x in cpu["checks"]) == 760, "CPU cuts"
    )
    require(
        all(
            value > threshold
            for value, threshold in zip(
                cpu["fault_stats"].values(), cpu["thresholds"], strict=True
            )
        ),
        "fault thresholds",
    )
    require(len(second["whitening"]) == 24, "invariance sweep")
    require(
        {(r["lam"], r["seed"], r["method"]) for r in first["sweep"]}
        == set(
            itertools.product((1e-8, 0.0001, 0.01, 0.1), seeds, ["ridge", "woodbury"])
        ),
        "penalty sweep",
    )
    require(
        all(
            r["lam"] == 1e-8 or "factorization_failure" not in r for r in first["sweep"]
        ),
        "unexpected failed factorization",
    )
    rows = first["rows"]
    require(
        len(rows) == 9
        and {(r["seed"], r["rho"]) for r in rows}
        == set(itertools.product(seeds, rhos)),
        "geometry",
    )
    require(len(first["anchor"]) == 3 and len(first["sweep"]) == 24, "controls")
    for r in rows + first["anchor"]:
        batches = r["batches"]
        m = r["mse"]
        ms = r["median_ms"]
        require(
            len(batches) == 4
            and all(mean(z["mse"][k] for z in batches) == v for k, v in m.items()),
            "mse",
        )
        require(
            all(median(z["ms"][k] for z in batches) == v for k, v in ms.items()),
            "timing",
        )
        require(
            r["speedup"] == ms["full32"] / ms["ridge"]
            and r["mse_gap"] == abs(m["ridge"] - m["full64"]),
            "ratios",
        )
        require(mean(z["vs_fp64"] for z in batches) == r["vs_fp64"], "oracle")
        require(
            r["passes"]
            == {
                "mse": m["ridge"] <= 0.01,
                "window": m["ridge"] < 0.5 * m["window256"],
                "oracle": abs(m["ridge"] - m["full64"]) <= 1e-4
                and r["vs_fp64"] <= 1e-4,
                "speed": ms["full32"] >= 2 * ms["ridge"],
                "cg": m["ridge"] <= 0.8 * m["cg8"]
                or (
                    ms["ridge"] <= 0.8 * ms["cg8"]
                    and abs(m["ridge"] - m["cg8"]) <= 1e-4
                ),
                "shuffled": min(m["shuffled_values"], m["shuffled_keys"]) >= 0.5,
            },
            "decision",
        )
    gate1 = {k: all(r["passes"][k] for r in rows) for k in rows[0]["passes"]}
    geometry = {
        "worst_mse": max(r["mse"]["ridge"] for r in rows),
        "max_window_ratio": max(
            r["mse"]["ridge"] / r["mse"]["window256"] for r in rows
        ),
        "worst_mse_gap": max(r["mse_gap"] for r in rows),
        "max_prediction_mse": max(r["vs_fp64"] for r in rows),
        "worst_individual_error": max(
            b["max_abs_final"] for r in rows for b in r["batches"]
        ),
        "min_speedup": min(r["speedup"] for r in rows),
        "max_cg_time_ratio": max(
            r["median_ms"]["ridge"] / r["median_ms"]["cg8"] for r in rows
        ),
        "min_key_shuffle": min(r["mse"]["shuffled_keys"] for r in rows),
        "min_response_shuffle": min(r["mse"]["shuffled_values"] for r in rows),
        "anchor_pass": all(
            all(r["passes"].values()) and r["seminar_window"] for r in first["anchor"]
        ),
        "cholesky_failures": [
            (r["seed"], r["lam"])
            for r in first["sweep"]
            if "factorization_failure" in r
        ],
    }
    types = ["flash", "linear", "delta", "ridge"]
    idx = table(second, types)
    for r in idx.values():
        require(
            [e["rho"] for e in r["evaluation"]] == rhos and r["steps"] == 500,
            "MQAR protocol",
        )
        for e in r["evaluation"]:
            require(
                e["accuracy"] == e["correct"] / e["total"]
                and abs(e["input_cosine"] - e["rho"]) < 1e-5,
                "accuracy",
            )
    recall = {
        k: [
            mean(idx[s, k, None]["evaluation"][i]["accuracy"] for s in seeds)
            for i in range(3)
        ]
        for k in types
    }
    gate2 = {
        "ridge": all(
            idx[s, "ridge", None]["evaluation"][1]["accuracy"] >= 0.95 for s in seeds
        ),
        "delta": all(
            idx[s, "delta", None]["evaluation"][1]["accuracy"] < 0.50 for s in seeds
        ),
    }
    transforms = [z for r in idx.values() for z in r["trained_invariance"]]
    gate2["orthogonal_recall"] = len(transforms) == 24 and all(
        abs(z["accuracy"] - z["transformed_accuracy"]) <= 0.01
        for z in transforms
        if z["transform"] == "orthogonal"
    )

    def rel(z):
        return {
            name: [
                mean(
                    r["relative_l2"]
                    for r in z
                    if r["transform"] == name and r["lam"] == lam
                )
                for lam in (1e-12, 1e-4, 0.01, 0.1)
            ]
            for name in ["orthogonal", "anisotropic"]
        }

    types = ["window", "delta", "ridge", "hybrid"]
    idx = table(third, types)
    for s in seeds:
        require(
            len({idx[s, k, None]["order_hash"] for k in types}) == 1, "unpaired batches"
        )
    for r in idx.values():
        require(
            r["steps"] == 599
            and r["evaluation"]["bytes"] == third["corpus"]["test"]["bytes"] == 376707,
            "bytes",
        )
        require(6 <= r["at_six_seconds"]["seconds"] < 6.5, "timed evaluation")
    prefix = [v for r in idx.values() for z in r["prefix"] for v in z["max_abs"]]
    require(len(prefix) == 432, "prefix count")

    def bpb(s, k):
        return idx[s, k, None]["evaluation"]["bpb"]

    lm = {
        k: {
            field: mean(idx[s, k, None]["evaluation"][field] for s in seeds)
            for field in ["bpb", "after512", "after1024"]
        }
        for k in types
    }
    for k in types:
        lm[k]["six_seconds"] = mean(
            idx[s, k, None]["at_six_seconds"]["evaluation"]["bpb"] for s in seeds
        )
    paired = {
        k: {
            base: [bpb(s, base) - bpb(s, k) for s in seeds]
            for base in ["window", "delta"]
        }
        for k in ["ridge", "hybrid"]
    }
    arms = {
        k: {"window": min(z["window"]) >= 0.20, "delta": min(z["delta"]) > 0}
        for k, z in paired.items()
    }
    gate3 = {
        "quality": any(all(v.values()) for v in arms.values()),
        "prefix": all(v == 0 for v in prefix),
    }
    lengths = [512, 1024, 2048, 4096]
    types = ["flash", "delta", "ridge", "ridge32"]
    idx = table(fourth, types, lengths)
    for r in idx.values():
        tokens = r["steps"] * 2 * r["L"]
        require(
            tokens / r["energy_j"] == r["tok_per_j"]
            and tokens / r["seconds"] == r["tokens_per_s"],
            "throughput",
        )
        require(median(r["batch_ms_per_step"]) == r["ms_per_step"], "latency")
    performance = {
        n: {
            k: {
                field: median(idx[s, k, n][field] for s in seeds)
                for field in [
                    "ms_per_step",
                    "peak_vram_mb",
                    "tokens_per_s",
                    "tok_per_j",
                    "nvml_avg_power_w",
                    "energy_j",
                ]
            }
            for k in types
        }
        for n in lengths
    }
    ratios = {
        k: {
            base: [
                idx[s, k, 4096]["ms_per_step"] / idx[s, base, 4096]["ms_per_step"]
                for s in seeds
            ]
            for base in ["flash", "delta"]
        }
        for k in ["ridge", "ridge32"]
    }
    gate4 = {k: max(v) <= 1.35 for k, v in ratios["ridge"].items()}
    idle = read("idle")
    require(
        idle["mib"] < 50 and idle["unix"] > max(r["finished_unix"] for r in runs),
        "release",
    )
    total = sum(r["nvml"]["seconds"] for r in runs)
    energy = sum(r["nvml"]["energy_j"] for r in runs)
    span = max(r["finished_unix"] for r in runs) - min(r["started_unix"] for r in runs)
    require(span < 45 * 60, "time budget")
    conditions = [gate1, gate2, gate3, gate4]
    decisions = ["PASS" if all(g.values()) else "FAIL" for g in conditions]
    return {
        "overall": "PASS" if all(v == "PASS" for v in decisions) else "FAIL",
        "gates": decisions,
        "conditions": conditions,
        "by_gate": {
            k: {"status": v, "pass_conditions": z}
            for k, v, z in zip(inputs, decisions, conditions)
        },
        "seeds": seeds,
        "rhos": rhos,
        "streaming": geometry,
        "recall": recall,
        "whitening_lambdas": [1e-12, 1e-4, 0.01, 0.1],
        "full_rank_relative_l2": rel(second["whitening"]),
        "trained_relative_l2": rel(transforms),
        "language": lm,
        "paired_bpb_savings": paired,
        "lm_conditions": arms,
        "prefix_cases": len(prefix),
        "prefix_passed": prefix.count(0.0),
        "cpu_mutations": cpu["mutations"],
        "planted_faults": cpu["detected"],
        "timing": performance,
        "latency_ratios": ratios,
        "WEIGHTS": 0,
        "device": first["device"],
        "nvml_avg_power_w": energy / total,
        "energy_j": energy,
        "peak_vram_mb": max(r["nvml"]["peak_vram_mb"] for r in runs),
        "peak_allocated_mib": max(
            [r["nvml"]["peak_allocated_mib"] for r in runs]
            + [
                r["nvml_train"]["peak_allocated_mib"]
                for r in second["rows"] + third["rows"]
            ]
        ),
        "post_mib": idle["mib"],
        "four_completed_runs_seconds": total,
        "run_span_seconds": span,
        "preflight_to_release_seconds": idle["unix"] - read("preflight")["unix"],
        "max_gpu_time_seconds": 45 * 60,
        "reserved_mib": idle["reserved_mib"],
        "accounting": "Four complete measured runs. Trapezoidal NVML integration, MiB including driver reserve for peaks. Excludes setup, idle, and interrupted first geometry attempt.",
    }


if __name__ == "__main__":
    result = json.dumps(verdict(), indent=2, allow_nan=False) + "\n"
    dest = root / "STAGE1_VERDICT.json"
    if sys.argv[1:] == ["--write"]:
        dest.write_text(result)
    require(dest.read_text() == result, "stale verdict")
    print(json.loads(result)["gates"])
