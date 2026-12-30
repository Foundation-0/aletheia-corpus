"""Compute paired results from unrounded measurements. The decision uses only FRESH."""

import sys, math
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from lock import *


def annotate(x, a, b, j):
    gain = a["kl"] - j["kl"]
    x.update(
        retention=(a["kl"] - x["kl"]) / gain if gain else None,
        wins_A=int(x["kl"] < a["kl"]),
        wins_B3=int(x["kl"] < b["kl"]),
    )


def analyse(domain):
    raw = record("evaluate_" + domain)
    check(raw["freeze"] == sha(FREEZE), domain)
    rows = raw["rows"]
    check(list(rows) == TAGS, domain)
    for tag, row in rows.items():
        n = sum(row[k]["targets"] for k in SPLITS)
        check(n == 22528, "pool size")
        pool = {
            m: math.fsum(row[k][m] * row[k]["targets"] for k in SPLITS) / n
            for m in ("kl", "nll", "entropy")
        }
        pool.update(targets=n, ppl=math.exp(pool["nll"]))
        row["pool"] = pool
    windows = {}
    summary = {}
    for tag, row in rows.items():
        windows[tag] = {}
        summary[tag] = {}
        for k in SPLITS + ["pool"]:
            x = {m: row[k][m] for m in ("kl", "nll", "entropy", "ppl", "targets")}
            a, b, j = [rows[name][k] for name in ("A", "B3", J)]
            annotate(x, a, b, j)
            if k != "pool":
                w = row[k]["windows"]
                check(len(w) == (32 if k == "long" else 8), "size")
                for i, item in enumerate(w):
                    annotate(item, a["windows"][i], b["windows"][i], j["windows"][i])
                windows[tag][k] = w
            else:
                w = sum(windows[tag].values(), [])
            for name in ("wins_A", "wins_B3"):
                x[name] = sum(item[name] for item in w)
            summary[tag][k] = x
    save(RES / ("windows_" + domain + ".json"), windows)
    save(RES / ("summary_" + domain + ".json"), summary)
    return summary


def replay():
    prior = {}
    for i in range(4):
        prior.update(read(S23 / f"results/test_{i}.json")["result"])
    rows = record("evaluate_DIAGNOSTIC_OLD_TEST")["rows"]
    checks = {}
    fields = ("kl", "ppl", "top1_pct", "targets")
    for tag in ["A", "B3", J, "F05_R05"]:
        original = prior["plus_R" if tag == "F05_R05" else tag]
        checks[tag] = {}
        for k in SPLITS:
            old, new = original[k], rows[tag][k]
            checks[tag][k] = dict(
                hashes=all(
                    old[x] == new[x] for x in ("logit_sha256", "logit_sha256_128")
                ),
                scores=all(old[x] == new[x] for x in fields),
                windows=all(
                    u[x] == v[x]
                    for u, v in zip(old["windows"], new["windows"], strict=True)
                    for x in fields
                ),
            )
    return checks


def audit():
    sel = verify()
    tag = sel["BEST_KL"]
    arm = sel["arms"][tag]
    fresh = analyse("FRESH")
    old = analyse("DIAGNOSTIC_OLD_TEST")
    b = fresh["B3"]
    x = fresh[tag]
    gates = {
        k: arm[k]["kl"] < sel["controls"][k]["B3"]["kl"] for k in ("hyper", "selection")
    }
    for k in SPLITS + ["pool"]:
        gates["kl_" + k] = x[k]["kl"] < b[k]["kl"]
        gates["retention_" + k] = fresh["A"][k]["kl"] > fresh[J][k]["kl"] and x[k][
            "retention"
        ] >= (0.993 if k == "pool" else 0.99)
        if k != "pool":
            gates["ppl_" + k] = x[k]["ppl"] <= b[k]["ppl"]
    for center, threshold in [("A", 54), ("B3", 48)]:
        gates["wins_" + center] = x["pool"]["wins_" + center] >= threshold
        gates["null_" + center] = fresh["null_" + center]["pool"]["wins_" + center] == 0
    storage = read(RES / "storage.json")
    gates["storage"] = (
        storage["header_identical"]
        and storage["extra_bytes"] == 0
        and storage["winner"] == tag
    )
    cold = record("cold")["FRESH"]
    gates["cold"] = sum(r["blocks"] for r in cold.values()) == 176 and all(
        r["identical"] and r["max_abs_logit_diff"] == 0 for r in cold.values()
    )
    jobs = [
        "norm",
        "reference_job",
        "evaluate_FRESH",
        "evaluate_DIAGNOSTIC_OLD_TEST",
        "cold",
    ]
    if (RES / "initial_fit.json").exists():
        jobs.append("initial_fit")
    teardown = {}
    for job in jobs:
        receipt = read(RES / (job + ".json"))
        teardown[job] = dict(
            allocated=receipt["cleanup_bytes"],
            oom=receipt["oom"],
            gpu_mib=int((RES / (job + ".gpu_mib")).read_text()),
        )
    gates["teardown"] = all(
        t["allocated"] == t["oom"] == 0 and t["gpu_mib"] < 50 for t in teardown.values()
    )

    def contrast(p, q):
        return {k: fresh[p][k]["kl"] - fresh[q][k]["kl"] for k in SPLITS + ["pool"]}

    effects = dict(
        ranking=contrast("F05_R0", "F05_R05"),
        strict=contrast("F0_R0", "F05_R0"),
        fit_r0=contrast("F0_R0_grid", "F05_R0"),
        fit_r05=contrast("F0_R05", "F05_R05"),
        scalar_minus_strict=contrast("scalar", "F0_R0"),
    )
    result = dict(
        verdict="PROMOTE_V2" if all(gates.values()) else "KEEP_V1",
        BEST_KL=tag,
        gates=gates,
        freeze=sha(FREEZE),
        effects=effects,
        ranking_survives=effects["ranking"]["arc"] < 0,
        fit_benefit=all(effects[k]["arc"] < 0 for k in ("fit_r0", "fit_r05")),
        teardown=teardown,
        diagnostic_replay=replay(),
    )
    save(RES / "decision.json", result)
    print(result["verdict"], [k for k, v in gates.items() if not v])


if __name__ == "__main__":
    audit()
