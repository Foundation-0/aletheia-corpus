"""Recompute the decision from the frozen selection and independent score receipts."""

import sys, math
from pathlib import Path
from statistics import mean, median

sys.path.insert(0, str(Path(__file__).resolve().parent))
from lock import *


def aggregate(split):
    parts = (
        [record("curves_" + split)]
        if split != "long"
        else [record("curves_long_" + str(j)) for j in range(4)]
    )
    rows = {}
    for tag in parts[0]:
        row = {}
        if tag != "teacher":
            layers = []
            for i in range(42):
                items = [p[tag]["layers"][i] for p in parts]
                err = sum(v["l2"] ** 2 for v in items)
                den = sum((v["l2"] / v["relative"]) ** 2 for v in items)
                layers.append(
                    dict(
                        mse=mean(v["mse"] for v in items),
                        l2=math.sqrt(err),
                        relative=math.sqrt(err / den),
                    )
                )
            row["layers"] = layers
        stats = {}
        for k in parts[0][tag]["kurtosis"]:
            moments = [p[tag]["kurtosis"][k] for p in parts]
            n, s, s2, s3, s4 = map(sum, zip(*(m["raw"] for m in moments)))
            m = s / n
            kurt = (s4 / n - 4 * m * s3 / n + 6 * m * m * s2 / n - 3 * m**4) / (
                s2 / n - m * m
            ) ** 2
            stats[k] = dict(activation=kurt, weight=moments[0]["weight"])
        row["kurtosis"] = stats
        rows[tag] = row
    return rows


def summarize(sel, rows, curves):
    tags = sel["tags"]
    parent = sel["primary"]
    winner = sel["BEST"]
    hyper = sel["hyper"]

    def vector(tag, key="kl"):
        return [rows[tag][s][key] for s in SPLITS]

    def delta(tag, base, key="kl"):
        return [x - y for x, y in zip(vector(tag, key), vector(base, key))]

    def wins(tag, base):
        return [
            sum(
                a["kl"] < b["kl"]
                for a, b in zip(
                    rows[tag][s]["windows"], rows[base][s]["windows"], strict=True
                )
            )
            for s in SPLITS
        ]

    count = vector("A", "targets")
    check(count == [2048, 16384, 2048, 2048], "test size")

    def pooled(values):
        return sum(x * n for x, n in zip(values, count)) / sum(count)

    layers = {
        tag: [
            {
                key: pooled([curves[s][tag]["layers"][i][key] for s in SPLITS])
                for key in ("mse", "relative")
            }
            for i in range(42)
        ]
        for tag in tags
    }

    def region(tag, block, key="relative"):
        return mean(layers[tag][i][key] for i in block)

    def contrast(a, b):
        return {
            key: dict(
                first=region(a, range(42), key),
                second=region(b, range(42), key),
                first_lower=sum(u[key] < v[key] for u, v in zip(layers[a], layers[b])),
            )
            for key in ("mse", "relative")
        } | dict(first_tag=a, second_tag=b)

    comparisons = {tag: {base: wins(tag, base) for base in ("A", "B3")} for tag in tags}
    gains = delta("A", parent)
    readout = delta("A", "plus_R")
    retention = [u / v if v > 0 else None for u, v in zip(readout, gains)]
    total = pooled(readout) / pooled(gains) if pooled(gains) > 0 else None
    qualified = (
        sel["readout_wins"]
        and all(r is not None and r >= 0.99 for r in retention)
        and total is not None
        and total >= 0.993
    )
    gates = dict(
        hyper=hyper[winner]["kl"] < hyper["B3"]["kl"],
        split_kl=max(delta(winner, "B3")) <= 0,
        split_ppl=max(delta(winner, "B3", "ppl")) <= 0,
        wins_A=sum(comparisons[winner]["A"]) >= 54,
        wins_B3=sum(comparisons[winner]["B3"]) >= 48,
        null_A=sum(comparisons["null_A"]["A"]) == 0,
        null_B3=sum(comparisons["null_B3"]["B3"]) == 0,
        norm=winner != "plus_R" or qualified,
    )
    lut = sel["choices"]["LUT_per_proj"]
    shift = hyper["LUT_fixed"]["kl"] - hyper[lut]["kl"]
    p1 = {
        k: hyper[k + "_90"]["kl"] - hyper[k + "_100"]["kl"]
        for k in ["J_local", "GS_local"]
    }
    p2 = delta(lut, "LUT_fixed")
    p3 = delta("plus_R", parent, "ppl")
    loss = sel["selection"]["plus_R"]["loss"] - sel["selection"][parent]["loss"]
    p4 = {
        label: {k: region(k, block) for k in ["GS_local_90", "J_local_90"]}
        for label, block in [
            ("early", range(24)),
            ("kv", range(22, 24)),
            ("late", range(24, 42)),
        ]
    }
    ratios = [v["GS_local_90"] / v["J_local_90"] for v in p4.values()]
    p5 = {g: contrast("J_dc_" + g, "J_local_" + g) for g in ("100", "90", "80")}
    p5["chosen"] = contrast(sel["choices"]["J_dc"], sel["choices"]["J_local"])
    for c in p5.values():
        c["inversion"] = (
            c["mse"]["second"] < c["mse"]["first"]
            and c["relative"]["second"] > c["relative"]["first"]
        )
    return dict(
        BEST=winner,
        gates=gates,
        comparisons=comparisons,
        kl_delta=delta(winner, "B3"),
        ppl_delta=delta(winner, "B3", "ppl"),
        norm=dict(retention=retention, pooled=total, qualified=qualified),
        P1=dict(delta=p1, passed=max(p1.values()) < 0),
        P2=dict(
            gain=shift, delta=p2, passed=shift >= 0.0002 and sum(x < 0 for x in p2) >= 3
        ),
        P3=dict(ppl_delta=p3, loss_delta=loss, passed=max(p3) < 0 and loss > 0),
        P4=dict(
            drift=p4,
            ratios=ratios,
            passed=ratios[0] < 1 and ratios[1] < 1 and abs(ratios[2] - 1) <= 0.01,
        ),
        P5=p5,
        layers=layers,
    )


def audit():
    sel = verify()
    check(read(RES / "overlap.json")["freeze"] == sha(FREEZE), "freeze")
    rows = {}
    for j in range(4):
        rows.update(record("test_" + str(j)))
    check(set(rows) == set(sel["tags"]), "arm coverage")
    parity = {}
    for tag in ["A", "B3"]:
        old = read(PRIOR / ("evaluate_" + tag + ".json"))["result"]
        parity[tag] = sum(
            old[s][k] != v for s in SPLITS for k, v in rows[tag][s].items()
        )
    check(
        sum(parity.values()) == 0 and sel["hyper"]["B3"]["kl"] == 0.04411234635470919,
        "replay",
    )
    cold = record("cold")
    check(
        cold["winner"] == sel["BEST"]
        and cold["model_sha256"] == read(RES / "storage.json")["sha256"],
        "candidate",
    )
    for split, r in cold["splits"].items():
        warm = rows[sel["BEST"]][split]
        check(
            r["blocks"] == warm["logit_sha256_128"]
            and r["sha256"] == warm["logit_sha256"]
            and r["max_abs_logit_diff"] == 0,
            "cold",
        )
    check(sum(len(r["blocks"]) for r in cold["splits"].values()) == 176, "blocks")
    gpu = {}
    for f in sorted(RES.glob("*.json")):
        r = read(f)
        if "cleanup_bytes" in r:
            gpu[f.stem] = {
                k: r[k] for k in ["peak_mib", "cleanup_bytes", "oom", "seconds"]
            }
            check(r["cleanup_bytes"] == r["oom"] == 0, "teardown")
    curves = {k: aggregate(k) for k in SPLITS}
    report = summarize(sel, rows, curves)
    from diagnostics import describe

    save(RES / "diagnostics.json", describe(sel, curves, rows))
    report["gates"].update(replay=True, cold=True, cleanup=True)
    report["verdict"] = "PROMOTE_V2" if all(report["gates"].values()) else "KEEP_B3"
    save(
        RES / "verification.json",
        dict(controls=parity, cold=cold, gpu=gpu, freeze=sha(FREEZE)),
    )
    save(RES / "curves.json", curves)
    save(RES / "decision.json", report)
    print(report["verdict"], report["gates"])


if __name__ == "__main__":
    audit()
