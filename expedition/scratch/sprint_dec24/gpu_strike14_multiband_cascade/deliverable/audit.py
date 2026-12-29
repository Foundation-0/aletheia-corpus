"""Recompute aggregates, verify the independent receipts and apply the quality gates."""

import csv, gzip, json, math, statistics, sys
from collections import defaultdict, Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from meter import integrate, aggregate, session_metrics


def read(path):
    return json.loads(path.read_text())


def check(value, why):
    if not value:
        raise ValueError(why)


def verify(out):
    check(read(out / "pre.json") == read(out / "post.json"), "input change")
    reference = read(HERE / "reference.json")
    for stage in ("baseline", "cascade"):
        r = read(out / (stage + ".json"))
        check(
            r["cleanup_bytes"] == 0
            and int((out / (stage + ".post_exit_mib")).read_text()) < 50,
            "teardown",
        )
        check(r["sources"][:3] == reference["sources"], "split")
        for split, arms in reference["quality"].items():
            for arm, scores in arms.items():
                check(r["quality"][split][arm] == scores, "reference drift")
        with gzip.open(out / (stage + ".csv.gz"), "rt") as f:
            rows = csv.reader(f)
            next(rows)
            samples = [tuple(map(float, row)) for row in rows]
        session = r["session"]
        check(
            session == session_metrics(samples, session["start"], session["end"]),
            "session power replay",
        )
        for w in r.get("timed", []):
            replay = integrate(samples, w["start"], w["end"], w["tokens"])
            for k, v in replay.items():
                check(w[k] == v, "energy replay " + k)
    for splits in r["quality"].values():
        check(
            set(splits) == {"diag_affine", "raw", "cascade", "1", "2", "3", "4", "5"},
            "arms",
        )
        for row in splits.values():
            check(len(row["windows"]) == 8, "window count")
            nll, kl, t1 = map(statistics.mean, zip(*row["windows"]))
            for measured, recorded in zip(
                (math.exp(nll), kl, 100 * t1), (row["ppl"], row["kl"], row["top1_pct"])
            ):
                check(abs(measured - recorded) < 1e-10, "score replay")
    for a in ["1", "2", "3"]:
        fit = read(out / f"fit_{a}.json")
        check(
            len(fit) == 231
            and sum(v["rows"] * v["groups"] for v in fit.values()) == 49133568,
            "coverage",
        )
        check(len(r["trajectory"][a]) == 124, "visits")
    by_type = defaultdict(list)
    for name, row in fit.items():
        j = row["index"]
        check(
            row["pair"] == r["grid"][j] and row["cv_sse"][j] == min(row["cv_sse"]),
            "selection",
        )
        check(
            len(row["cv_delta_by_window"]) == 8
            and math.isclose(
                sum(row["cv_delta_by_window"]) + row["base_sse"],
                row["cv_sse"][j],
                rel_tol=1e-10,
            ),
            "fold costs",
        )
        by_type[name.split(".")[-1]].append(row)
    stats = {}
    for name, rows in by_type.items():
        base = sum(v["base_sse"] for v in rows)
        loss = sum(min(v["cv_sse"]) for v in rows)
        scalar = sum(min(v["cv_sse"][:3]) for v in rows)
        stats[name] = dict(
            count=len(rows),
            changed=sum(v["changed"] for v in rows),
            choices=dict(Counter(v["index"] for v in rows)),
            reductions_pct=dict(
                vs_identity=100 * (1 - loss / base),
                vs_scalar_grid=100 * (1 - loss / scalar),
            ),
        )
    check(r["permutations_checked"] == 231, "null")
    check(
        r["memory_roundtrip"]
        == dict(
            storage="RAM", tensors=232, max_logit_diff={"eval_in": 0.0, "eval_ood": 0.0}
        ),
        "RAM roundtrip",
    )
    best = r["best"]
    ood = r["quality"]["eval_ood"]
    ind = r["quality"]["eval_in"]
    check(best == min(["3", "4"], key=lambda k: ood[k]["kl"]), "candidate")
    order = ["raw", best, best, "raw"] * 2
    check([w["arm"] for w in r["timed"]] == order, "paired order")
    rates = {}
    for arm in ("raw", best):
        timed = [w for w in r["timed"] if w["arm"] == arm]
        check([w["rep"] for w in timed] == list(range(4)), "prompt pairing")
        check(aggregate(timed) == r["by_arm"][arm], "timing aggregates")
        rates[arm] = [64000 / w["event_ms"] for w in timed]
    deltas = [100 * (b / a - 1) for a, b in zip(rates["raw"], rates[best])]
    check(statistics.median(deltas) == r["paired_median_pct"], "speed")
    reduction = 100 * (1 - ood[best]["kl"] / ood["raw"]["kl"])
    wins = sum(x[1] < y[1] for x, y in zip(ood[best]["windows"], ood["raw"]["windows"]))
    criteria = dict(
        ood_kl=reduction >= 15 and ood[best]["kl"] <= 0.033516,
        ppl=ood[best]["ppl"] < 5.107906
        and ind[best]["ppl"] < 20.966580
        and all(
            s[best]["ppl"] < min(s["raw"]["ppl"], s["diag_affine"]["ppl"])
            for s in (ood, ind)
        ),
        top1=all(s[best]["top1_pct"] > s["raw"]["top1_pct"] for s in (ood, ind)),
        windows=wins == 8,
        null=all(s["5"]["kl"] > s["raw"]["kl"] for s in (ood, ind)),
    )
    mechanism = dict(
        ood=ood["3"]["kl"] < ood["cascade"]["kl"],
        orthogonal=r["local"]["median_after"] < r["local"]["median_before"],
    )
    return dict(
        best=best,
        ood_reduction_pct=reduction,
        wins=wins,
        K1=all(criteria.values()),
        criteria=criteria,
        K2=all(mechanism.values()),
        mechanism=mechanism,
        speed_ok=abs(statistics.median(deltas)) <= 1,
        zero_bytes=r["layout_check"]["extra_bytes"] == 0,
        disk_reload=None,
        by_type=stats,
        event_tps=rates,
    )


if __name__ == "__main__":
    print(
        json.dumps(
            verify(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "results"),
            indent=2,
        )
    )
