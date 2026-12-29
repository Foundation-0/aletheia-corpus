"""Pure CPU reduction of the frozen window scores and decoder receipts."""

from pathlib import Path
import hashlib, json, itertools, math, statistics

R = Path(__file__).resolve().parent / "results"
splits = ["eval_in", "eval_ood", "arc"]
stages = [
    "teacher",
    "controls",
    "jacobi",
    "gs90",
    "gs100",
    "select",
    "reference",
    "parity",
    "arms",
    "cold",
    "local",
    "decode",
]


def load(tag):
    return json.loads((R / (tag + ".json")).read_text())


def result(tag):
    return load(tag)["result"]


def probability(x, y):
    d = [a[0] - b[0] for a, b in zip(x, y, strict=True)]
    return sum(
        math.fsum(t * s for t, s in zip(d, pattern)) >= math.fsum(d)
        for pattern in itertools.product([-1, 1], repeat=len(d))
    ) / 2 ** len(d)


def compute():
    selection = result("select")
    b = selection["BEST"]
    rows = result("parity")["scores"] | result("arms")["scores"]
    summary = {}
    for tag, record in rows.items():
        summary[tag] = {}
        for k in splits:
            q = record[k]
            a, v = rows["A"][k], rows["v1"][k]

            def wins(parent):
                return sum(
                    x[1] < y[1]
                    for x, y in zip(q["windows"], parent["windows"], strict=True)
                )

            stats = dict(
                kl=q["kl"],
                ppl=q["ppl"],
                top1_pct=q["top1_pct"],
                wins_A=wins(a),
                wins_v1=wins(v),
                drop_pct=100 * (1 - q["kl"] / a["kl"]),
                pp=100 * (v["kl"] - q["kl"]) / a["kl"],
                ppl_p=probability(q["windows"], v["windows"]),
            )
            if "N_" + tag in rows:
                stats["R"] = (rows["N_" + tag][k]["kl"] - a["kl"]) / abs(
                    a["kl"] - q["kl"]
                )
            summary[tag][k] = stats
    trial = result("decode")
    ck = load("candidate")
    cold = result("cold")
    B = summary[b]
    r_drop = [summary["v1"][k]["R"] - B[k]["R"] for k in splits]
    gates = dict(
        kl=B["eval_in"]["pp"] >= 2 and all(z["pp"] > 0 for z in B.values()),
        wins=all(min(z["wins_A"], z["wins_v1"]) >= 6 for z in B.values()),
        nulls=all(
            z["wins_A"] == 0
            for tag, r in summary.items()
            if tag.startswith("N_")
            for z in r.values()
        ),
        ppl_A=all(B[k]["ppl"] < summary["A"][k]["ppl"] for k in splits),
        ppl_v1=all(z["ppl_p"] >= 0.05 for z in B.values()),
        storage=ck["bytes"] == 2949579424
        and ck["keys"] == 1008
        and ck["packed"] == 231
        and ck["delta_bytes"] == ck["extra_flops"] == 0,
        controls=max(result("parity")["errors"].values()) < 1e-6,
        reload=cold["max_logit_diff"] == cold["max_kl_diff"] == 0,
        rate=trial["retention_pct"] >= 95,
        allocation=len({r["allocated_peak_mib"] for r in trial["trials"]}) == 1,
        board_peak=len({r["peak_mib"] for r in trial["trials"]}) == 1,
        nvml=all(
            all(
                r[f] > 0
                for f in [
                    "nvml_avg_power_w",
                    "energy_j_per_tok",
                    "energy_tok_per_j",
                    "energy_wh_run",
                ]
            )
            for r in trial["trials"]
        ),
        hyper=selection["scores"][b]["hyper"]["kl"]
        < selection["scores"]["v1"]["hyper"]["kl"],
        reflection=sum(x >= 1 for x in r_drop) >= 2,
        cleanup=all(
            load(tag)["cleanup_bytes"] == 0
            and int((R / (tag + ".post_exit_mib")).read_text()) < 50
            for tag in stages
        ),
    )
    return dict(
        BEST=b,
        verdict="PROMOTE_V2" if all(gates.values()) else "KEEP_V1",
        gates=gates,
        R_drop=r_drop,
        summary=summary,
        freeze=hashlib.sha256((R / "freeze.sha256").read_bytes()).hexdigest(),
    )


def drift():
    local = result("local")
    records = result("parity")["scores"] | result("arms")["scores"]
    best = result("select")["BEST"]
    order = list(range(14)) + list(range(14, 38)) * 4 + list(range(38, 52))
    types = {
        int(k.split(".")[2]): v["kind"] for k, v in result("jacobi")["grid"].items()
    }
    out = {}
    for split in splits:
        panel = {}
        for i in range(52):
            visits = [j for j, t in enumerate(order) if t == i]
            rows = [v for k, v in local[split].items() if int(k.split(".")[2]) == i]
            aggregate = {key: math.fsum(r[key] for r in rows) for key in rows[0]}
            panel[i] = dict(
                kind=types[i],
                local=aggregate,
                drift={
                    k: [d[split]["drift"][j] for j in visits]
                    for k, d in records.items()
                    if k != "BF16"
                },
            )
        summary = {}
        for kind in sorted(set(types.values())) + ["shared_GDP", "outer_GDP"]:
            subset = [
                v
                for i, v in panel.items()
                if v["kind"] == kind
                or (
                    kind.endswith("_GDP")
                    and v["kind"] == "linear_attention"
                    and ((14 <= i < 38) == (kind == "shared_GDP"))
                )
            ]
            sse = {k: sum(v["local"][k] for v in subset) for k in subset[0]["local"]}
            summary[kind] = dict(
                layers=len(subset),
                relative_rms_pct={
                    k: 100
                    * statistics.mean(statistics.mean(v["drift"][k]) for v in subset)
                    for k in subset[0]["drift"]
                },
                local_sse_drop_pct={
                    k: 100 * (1 - sse[k] / sse["v1"])
                    for k in dict.fromkeys(["A", "M2", best])
                },
                local_wins=sum(v["local"][best] < v["local"]["v1"] for v in subset),
            )
        out[split] = dict(summary=summary, layers=panel)
    return out


if __name__ == "__main__":
    decision = compute()
    print(decision["verdict"], decision["gates"])
    for name, d in [("decision", decision), ("drift", drift())]:
        (R / (name + ".json")).write_text(
            json.dumps(d, indent=2, allow_nan=False) + "\n"
        )
