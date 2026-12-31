"""Reintegrate the independent, time-stamped board telemetry. No live GPU access."""

import sys, csv, io
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from tables69 import *


def frame(samples):
    need(
        len(samples) > 1 and all(len(v) == 3 and min(v) > 0 for v in samples),
        "board samples",
    )
    ns = [t[0] for t in samples]
    dt = np.diff(ns)
    need(min(dt) > 0 and np.median(dt) < 10_000_000, "polling")
    return ns


def integrate(points):
    energy = (
        sum((p[1] + q[1]) * (q[0] - p[0]) for p, q in itertools.pairwise(points)) / 2e12
    )
    sec = (points[-1][0] - points[0][0]) / 1e9
    need(energy > 0 and sec > 0, "duration")
    return energy, sec


def one_meter(item, n, trace, times):
    need(item["tokens"] == n and len(item["intervals"]) == 1, "meter population")
    start, end = item["intervals"][0]
    need(
        times[0] <= start[0] < end[0] <= times[-1] and min(start + end) > 0,
        "clock coverage",
    )
    v = (
        [start]
        + trace[
            bisect.bisect_right(times, start[0]) : bisect.bisect_left(times, end[0])
        ]
        + [end]
    )
    j, sec = integrate(v)
    same(len(v), item["samples"], "sample count")
    for k, a in dict(
        joules=j,
        seconds=sec,
        nvml_avg_power_w=j / sec,
        energy_wh_run=j / 3600,
        energy_tok_per_j=n / j,
        energy_j_per_tok=j / n,
    ).items():
        need(math.isclose(a, item[k], rel_tol=1e-12), "meter " + k)
    return dict(
        seconds=sec,
        joules=j,
        nvml_peak_MiB=max(q[2] for q in v) / 2**20,
        watts=j / sec,
        samples=len(v),
    )


def match_query(row, q):
    same(row["correct"], int(q["hit"]), "timed hits")
    same(row["replay"], q["replay_sha"], "timed replay")
    same(row["condition"], q["condition"], "timed condition")
    same(row["hop"], int(q["hop"]), "timed hop")
    same(row["length"], int(q["length"]), "timed length")
    same(row["clauses"], int(q["clauses"]), "timed clauses")
    same(sum(v["proposed"] for v in row["calls"]), int(q["nli"]), "timed NLI proposals")
    same(sum(v["prompts"] for v in row["calls"]), int(q["prompts"]), "timed prompts")
    need(0 < row["peak"] <= row["reserved"] < 8192 * 2**20, "allocation bound")


def rollup(rows):
    n = sum(r["length"] for r in rows)
    j = sum(r["joules"] for r in rows)
    sec = sum(r["seconds"] for r in rows)
    hits = sum(r["correct"] for r in rows)
    return dict(
        runs=len(rows),
        clauses=sum(r["clauses"] for r in rows),
        nli=sum(r["nli"] for r in rows),
        fraction=sum(r["nli"] for r in rows) / sum(r["clauses"] for r in rows),
        prompts=sum(r["prompts"] for r in rows),
        batches=sum(r["batches"] for r in rows),
        prompt_tokens=sum(r["prompt_tokens"] for r in rows),
        padded_tokens=sum(r["padded_tokens"] for r in rows),
        nli_seconds=sum(r["nli_seconds"] for r in rows),
        nli_share=sum(r["nli_seconds"] for r in rows) / sec,
        correct=hits,
        tokens=n,
        seconds=sec,
        tok_s=n / sec,
        allocated_MiB=max(r["peak"] for r in rows) / 2**20,
        reserved_MiB=max(r["reserved"] for r in rows) / 2**20,
        nvml_peak_MiB=max(r["nvml_peak_MiB"] for r in rows),
        mean_W=j / sec,J_per_tok=j/n,tok_per_J=n/j,board_only=True,
        J=j,
        J_correct=j / hits if hits else "NA",
        Wh=j / 3600,
    )


def hardware():
    data = restore("NVML.json.gz")
    same(data["units"], ["monotonic_ns", "mW", "bytes"], "telemetry units")
    trace = data["trace"]
    times = frame(trace)
    meters = data["meters"]
    dts = np.diff(times)
    j, sec = integrate(trace)
    total = dict(
        samples=len(trace),
        seconds=sec,
        median_poll_ms=float(np.median(dts) / 1e6),
        p99_poll_ms=float(np.quantile(dts, 0.99) / 1e6),
        max_poll_ms=float(dts.max() / 1e6),
        max_MiB=max(v[2] for v in trace) / 2**20,
        mean_W=j / sec,
        joules=j,
        Wh=j / 3600,
        board_only=True,
    )
    with (ROOT / "QUERIES.csv").open() as f:
        queries = {
            (q["split"], int(q["seed"]), int(q["case"]), q["arm"]): q
            for q in csv.DictReader(f)
        }
    expected = []
    for s in SEEDS:
        for p in TEST:
            for l in range(3):
                k = SEEDS.index(s) + p + l
                ci = 24 * l + 4 * (k % 3) + k % 4
                order = list(ARMS)
                random.Random(seed_for(s, p) + ci).shuffle(order)
                expected.extend((PARTS[p], s, ci, a) for a in order)
    rows = read("TIMINGS.json")
    same(len(rows), len(expected), "timing count")
    last = 0
    for k, row in zip(expected, rows, strict=True):
        same(tuple(row[q] for q in ["split", "seed", "ci", "arm"]), k, "randomization")
        same(row["tag"], "_".join(map(str, k)), "timed key")
        match_query(row, queries[k])
        m = meters[row["tag"]]
        row.update(one_meter(m, row["length"], trace, times))
        calls = row.pop("calls")
        row.update(
            nli=sum(c["proposed"] for c in calls),
            prompts=sum(c["prompts"] for c in calls),
            batches=sum(c["batches"] for c in calls),
            prompt_tokens=sum(c["tokens"] for c in calls),
            padded_tokens=sum(c["padded"] for c in calls),
            nli_seconds=sum(c["ns"] for c in calls) / 1e9,
            tok_s=row["length"] / row["seconds"],
            mean_W=row["watts"],Wh=row["joules"]/3600,J_per_tok=row["joules"]/row["length"],
            tok_per_J=row["length"]/row["joules"],board_only=True,
        )
        need(row["nli_seconds"] < row["seconds"], "duration overlap")
        a, b = m["intervals"][0]
        need(a[0] > last, "overlapping spans")
        last = b[0]
    same(set(meters), {r["tag"] for r in rows}, "meter coverage")
    agg = []
    for part, arm, length in itertools.product(["all", *PARTS[2:]], ARMS, [0, *LENS]):
        group = [
            r
            for r in rows
            if r["arm"] == arm
            and part in ("all", r["split"])
            and length in (0, r["length"])
        ]
        agg.append(dict(split=part, arm=arm, length=length or "all", **rollup(group)))
    return {
        "BOARD_TOTAL.json": (
            json.dumps(total, sort_keys=True, indent=2) + "\n"
        ).encode(),
        "HARDWARE.csv": csvdata(agg),
        "MEASUREMENTS.csv": csvdata(rows),
    }


if __name__ == "__main__":
    emit(hardware())
