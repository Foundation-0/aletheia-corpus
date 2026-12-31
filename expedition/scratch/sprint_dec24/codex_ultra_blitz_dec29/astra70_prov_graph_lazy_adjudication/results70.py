"""Derive all answer, resource and promotion tables from frozen observations."""

import bisect, csv, math, statistics, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fixtures70 import *


def table(name, rows):
    with (ROOT / name).open("w", newline="") as f:
        w = csv.DictWriter(f, list(rows[0]), lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def grouping(rows, key):
    groups = defaultdict(list)
    for r in rows:
        groups[key(r)].append(r)
    return groups


def population():
    for s in SEEDS:
        texts = doc_text(s)
        lens = {t: len(ids(t)) for t in texts}
        ops = dict(zip(texts, map(unpack, restore(f"DOC_{s}.json.gz")), strict=True))
        for c in doc_cases(s):
            yield c, lens, ops
    for n in LENGTHS:
        for s in SEEDS:
            for i in range(24):
                yield ood_case(s, n, i)
    for p in D.TEST:
        for s in SEEDS:
            cs, lens, ops = short_cases(s, p)
            for c in cs:
                yield c, lens, ops


def oracle(c, ops):
    ledger = D.Ledger()
    for t in c["seq"][:-1]:
        op = ops[t]
        if op[2]:
            D.D.apply(ledger, op, c["gold"].get(t, 3))
    x, rs, y, _ = ops[c["seq"][-1]]
    return (ledger.query(x, rs) if x and not y else "") or "NONE"


def build_rows(outputs):
    rows = []
    for a, (c, lens, ops) in zip(outputs, population(), strict=True):
        name, n, s, i = a["key"].split("/")
        need(
            [name, int(n), int(s), int(i)]
            == [c["test"], sum(lens[t] for t in c["seq"]), c["seed"], c["i"]],
            "grid order",
        )
        for arm in DOC_ARMS if name == DOC else ARMS:
            run = a["arms"].get(arm, {})
            out = (
                (c["baseline"] or "NONE")
                if arm == "0a"
                else oracle(c, ops)
                if arm == "4"
                else run["answer"]
            )
            ts = run.get("trace", [])
            ok = int(a["query"] == c["query"])
            hit = int(c["target"] == out and (name != OOD or ok))
            diag = a["diagnostic"]["answer"] if arm == PREV else ""
            row = dict(
                key=a["key"],
                suite=name,
                length=int(n),
                seed=int(s),
                trial=int(i),
                hops=c["h"],
                condition=c["condition"],
                arm=arm,
                query_ok=ok,
                target=c["target"],
                answer=out,
                hit=hit,
                decoy=c["decoy"] or "",
                diagnostic=diag,
                edges=a["edges"],
                graph_bytes=(a["plain_bytes"] if arm == CLAUSE else a["graph_bytes"])
                if arm in ["P1", "P2", CLAUSE, PREV]
                else "",
                calls=len(ts),
                tokens=sum(t["tokens"] for t in ts),
                body=sum(t["body"] for t in ts),
                latency_ns=run.get("ns", ""),
                lookup_ns=sum(t["lookup_ns"] for t in ts) if run else "",
                candidates=len(ts[-1]["options"]) - 1 if ts else 0,
                target_available=int(bool(ts) and c["target"] in ts[-1]["options"]),
                stream_sha=a["bpe"],
            )
            rows.append(row)
    return rows


def stats(group):
    count = len(group)
    hits = sum(r["hit"] for r in group)
    tokens = sum(r["tokens"] for r in group)
    body = sum(r["body"] for r in group)
    source = sum(r["length"] for r in group)
    return dict(
        correct=hits,
        n=count,
        accuracy=hits / count,
        none=sum(r["answer"] == "NONE" for r in group),
        calls=sum(r["calls"] for r in group),
        prompt_tokens=tokens,
        record_tokens=body,
        compression=source / tokens if tokens else "",
        record_compression=source / body if body else "",
        mean_latency_ms=statistics.mean(r["latency_ns"] for r in group) / 1e6
        if tokens
        else "",
        mean_lookup_ms=statistics.mean(r["lookup_ns"] for r in group) / 1e6
        if tokens
        else "",
    )


def aggregate(rows):
    allrows = rows + [
        dict(r, suite="T1-T3") for r in rows if r["suite"].startswith("T")
    ]

    def gen(cols, split):
        data = []
        for key, group in grouping(
            allrows,
            lambda r: tuple(
                r[x] if x != "length" or split or r["suite"] == OOD else "all"
                for x in cols
            ),
        ).items():
            data.append(dict(zip(cols, key, strict=True)) | stats(group))
        return data

    return (
        gen(["suite", "length", "arm"], False),
        gen(["suite", "length", "arm", "hops"], False),
        gen(["suite", "length", "arm", "seed"], True),
        gen(["suite", "length", "arm", "condition"], False),
    )


def integrate(trace, times, v):
    ((a, b),) = v["intervals"]
    points = (
        [a]
        + trace[bisect.bisect_right(times, a[0]) : bisect.bisect_left(times, b[0])]
        + [b]
    )
    return max(p[2] for p in points)


def hardware(meter, rows):
    trace = meter["trace"]
    times = [r[0] for r in trace]
    lookup = {r["key"] + "/" + r["arm"]: r for r in rows}
    buckets = defaultdict(list)
    for key, v in meter["meters"].items():
        parts = key.split("/")
        test, n = parts[:2]
        stage = (
            "live"
            if test == "live"
            else "diagnostic"
            if parts[-1] == "diagnostic"
            else "grid"
        )
        case = lookup.get(key)
        if stage == "grid":
            need(case and case["latency_ns"] <= v["seconds"] * 1e9, "measurement join")
        buckets[stage, OOD if stage == "live" else test, int(n), parts[-1]].append(
            (v, integrate(trace, times, v), case)
        )
    data = []
    for (stage, test, n, arm), vs in buckets.items():
        obs = [v[0] for v in vs]
        sec = sum(v["seconds"] for v in obs)
        j = sum(v["joules"] for v in obs)
        count = sum(v["tokens"] for v in obs)
        data.append(
            dict(
                phase=stage,
                suite=test,
                length=n,
                operation=arm,
                intervals=len(vs),
                seconds=sec,
                allocated_MiB=max(v["allocated"] for v in obs) / 2**20,
                reserved_MiB=max(v["reserved"] for v in obs) / 2**20,
                nvml_peak_MiB=max(p for _, p, _ in vs) / 2**20,
                board_only=True,
                mean_W=j / sec,
                Wh=j / 3600,
                joules=j,
                J_per_source_tok=j / count,
                source_tok_per_J=count / j,
                ingest_tok_s=count / sec if arm == "ingest" else "",
                wall_ms_per_interval=1e3 * sec / len(vs),
            )
        )
    seconds = (times[-1] - times[0]) / 1e9
    joules = sum((b[0] - a[0]) * (b[1] + a[1]) for a, b in zip(trace, trace[1:])) / 2e12
    total = dict(
        board_only=True,
        disclaimer="NVML GPU board only. Excludes host CPU, RAM and wall conversion losses. Power readings may repeat.",
        poll_ms=5,
        samples=len(trace),
        median_gap_ms=statistics.median(b - a for a, b in zip(times, times[1:])) / 1e6,
        max_gap_ms=max(b - a for a, b in zip(times, times[1:])) / 1e6,
        seconds=seconds,
        mean_W=joules / seconds,
        Wh=joules / 3600,
        joules=joules,
        includes="All sampled time from before model load through teardown including pointer reconstruction, CPU work and idle gaps.",
        metered_interval_Wh=sum(r["Wh"] for r in data),
    )
    return data, total


def scaling(rows, hw, live):
    data = []
    for z in live:
        n = z["n"]
        group = [r for r in rows if r["suite"] == OOD and r["length"] == n]
        h = [r for r in hw if r["suite"] == OOD and r["length"] == n]
        graph = [r for r in h if r["operation"] in ("P1", "P2", "ingest")]
        ing = next(r for r in graph if r["operation"] == "ingest")
        r = dict(
            length=n,
            clauses=z["clauses"],
            graph_bytes=z["graph_bytes"],
            graph_KB=z["graph_bytes"] / 1000,
            max_graph_bytes=max(t["graph_bytes"] for t in group if t["arm"] == "P1"),
            ingest_tok_s=ing["ingest_tok_s"],
            ingest_mean_W=ing["mean_W"],
            ingest_Wh=ing["Wh"],
            ingest_J_per_tok=ing["J_per_source_tok"],
            ingest_tok_per_J=ing["source_tok_per_J"],
        )
        for col in ["allocated_MiB", "reserved_MiB", "nvml_peak_MiB"]:
            r[col] = max(q[col] for q in graph)
            r["all_controls_" + col] = max(q[col] for q in h)
        for arm in ARMS:
            selected = [v for v in group if v["arm"] == arm]
            a = stats(selected)
            r[arm + "_correct"] = a["correct"]
            r[arm + "_n"] = a["n"]
            if arm not in ["0a", "4"]:
                r[arm + "_ms"] = a["mean_latency_ms"]
                r[arm + "_compression"] = a["compression"]
            if arm in ("P1", "P2"):
                r[arm + "_lookup_ms"] = a["mean_lookup_ms"]
                r[arm + "_record_compression"] = a["record_compression"]
                both = [
                    v
                    for v in graph
                    if v["phase"] == "live" and v["operation"] in ["ingest", arm]
                ]
                j = sum(v["joules"] for v in both)
                r[arm + "_live_mean_W"] = j / sum(v["seconds"] for v in both)
                r[arm + "_live_Wh"] = j / 3600
                r[arm + "_live_J_per_tok"] = j / n
                r[arm + "_live_tok_per_J"] = n / j
        data.append(r)
    return data


def verdict(rows, scale, tear, causal):
    def hits(suite, arm, deep=False):
        return sum(
            v["hit"]
            for v in rows
            if v["arm"] == arm
            and (v["suite"].startswith("T") if suite == "T" else v["suite"] == suite)
            and (suite != OOD or v["length"] == 524288)
            and (not deep or v["hops"] >= 3)
        )

    k1 = {}
    for arm in ["P1", "P2", FLAT, "0a", "4"]:
        t = hits("T", arm)
        o = hits(OOD, arm)
        d = hits(OOD, arm, True)
        gain = d - hits(OOD, FLAT, True)
        k1[arm] = dict(
            short=t,
            ood512=o,
            deep=d,
            deep_gain_pp=100 * gain / 36,
            qualifies=arm in ("P1", "P2")
            and t > max(466, hits("T", FLAT))
            and o >= 54
            and 5 * gain >= 36,
        )
    null = {
        k: [sum(v["hit"] for v in vs), len(vs)]
        for k, vs in grouping(
            [r for r in rows if r["arm"] == NULL],
            lambda r: (
                r["suite"] + ("_" + str(r["length"]) if r["suite"] == OOD else "")
            ),
        ).items()
    }
    start, end = scale[0]["allocated_MiB"], scale[-1]["allocated_MiB"]
    prev = [r for r in rows if r["arm"] == PREV]
    fa = sum(v["diagnostic"] == v["decoy"] for v in prev)
    final = sum(v["answer"] == v["decoy"] for v in prev)
    gain = hits(DOC, PREV) - hits(DOC, CLAUSE)
    gates = dict(
        K1=any(z["qualifies"] for z in k1.values()),
        K2=end <= 1.05 * start
        and max(r["allocated_MiB"] for r in scale) <= 3600
        and tear["ooms"] == 0,
        K3=gain >= 18 and max(fa, final) * 20 <= 72,
        K4=all(20 * a <= b for a, b in null.values())
        and not causal["drift"]
        and tear["success"]
        and not (
            tear["allocated_bytes"]
            or tear["reserved_bytes"]
            or tear["WEIGHTS"]
            or tear["exit_code"]
        )
        and tear["post_mib"] < 50,
    )
    return dict(
        gates=gates,
        decision="PROMOTE" if all(gates.values()) else "DO_NOT_PROMOTE",
        release_condition="Invalid unless verify_astra70.py passes, including mutation, R4 and SHA256SUMS checks.",
        K1=k1,
        K2=dict(change_pct=100 * (end / start - 1), start_MiB=start, end_MiB=end),
        K3=dict(
            prev=hits(DOC, PREV),
            clause=hits(DOC, CLAUSE),
            gain_pp=100 * gain / 72,
            draft_diagnostic=fa,
            draft_final=final,
            n=72,
        ),
        null=null,
        registered=tear["registered"],
    )


def main():
    outputs = restore("OUTPUTS.json.gz")
    rows = build_rows(outputs)
    need(len(outputs) == 1080 and len(rows) == 7416, "population")
    table("QUERIES.csv", rows)
    for name, part in zip(
        ["BY_SUITE", "BY_HOP", "BY_SEED", "BY_CONDITION"], aggregate(rows), strict=True
    ):
        table(name + ".csv", part)
    hw, total = hardware(restore("NVML.json.gz"), rows)
    scale = scaling(rows, hw, load("LIVE.json"))
    table("HARDWARE.csv", hw)
    save("BOARD_TOTAL.json", total)
    table("SCALING_512K.csv", scale)
    gpu = load("PREFIX_GPU.json")
    causal = dict(
        grid=len(outputs),
        gpu=sum(t[1] for t in gpu),
        drift=sum(a != b for _, _, a, b in gpu)
        + sum(v["prefix"][2] != v["prefix"][3] for v in outputs),
        digest=pin([v["prefix"] for v in outputs]),
    )
    save("CAUSALITY.json", causal)
    v = verdict(rows, scale, load("GPU_TEARDOWN.json"), causal)
    save("STAGE1_VERDICT.json", v)
    print(json.dumps(v, indent=2))


if __name__ == "__main__":
    main()
